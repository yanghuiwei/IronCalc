//! Fast-path scanner for the `<sheetData>` element of large worksheets.
//!
//! `roxmltree` builds a full DOM for the whole worksheet part; on a 40 MB export-style sheet
//! with half a million cells that DOM (plus per-node string work) dominates open time. When a
//! sheet is large and carries no formulas, the cell records are a small fixed tag grammar
//! (`row` / `c` / `v` / `is` / `t`) that can be scanned straight off the raw UTF-8 bytes without
//! building any tree. Anything outside that grammar (formulas, unexpected tags, malformed
//! entities, …) makes the scan return `None`, and the caller falls back to the general
//! roxmltree path — so complex workbooks keep their exact old behaviour.

use std::borrow::Cow;

pub(crate) struct FastRow<'a> {
    pub(crate) r: Option<i32>,
    /// `Some(height)` when an `ht` attribute is present (already defaulted like the XML path).
    pub(crate) ht: Option<f64>,
    pub(crate) custom_height: bool,
    pub(crate) s: i32,
    pub(crate) custom_format: bool,
    pub(crate) hidden: bool,
    pub(crate) cells: Vec<FastCell<'a>>,
}

pub(crate) struct FastCell<'a> {
    pub(crate) r: &'a str,
    pub(crate) s: i32,
    pub(crate) t: Option<&'a str>,
    pub(crate) vm: Option<&'a str>,
    /// Decoded text of the single `<v>` child, when there is exactly one.
    pub(crate) v: Option<Cow<'a, str>>,
    /// Decoded concatenated `<t>` text of the first `<is>` child, when present.
    pub(crate) inline: Option<Cow<'a, str>>,
}

struct Scanner<'a> {
    xml: &'a str,
    b: &'a [u8],
    i: usize,
    end: usize,
}

#[inline]
fn is_tag_delim(c: u8) -> bool {
    c.is_ascii_whitespace() || c == b'>' || c == b'/'
}

impl<'a> Scanner<'a> {
    #[inline]
    fn skip_ws(&mut self) {
        while self.i < self.end {
            let c = self.b[self.i];
            if c == b' ' || c == b'\t' || c == b'\r' || c == b'\n' {
                self.i += 1;
            } else {
                break;
            }
        }
    }

    #[inline]
    fn starts_with(&self, pat: &[u8]) -> bool {
        self.b.len() >= self.i + pat.len() && &self.b[self.i..self.i + pat.len()] == pat
    }

    /// Parses a tag's attributes up to and including the closing `>` or `/>`.
    /// Returns `Some(true)` when the tag was self-closing.
    fn attrs<F: FnMut(&'a str, &'a str) -> Option<()>>(&mut self, mut f: F) -> Option<bool> {
        loop {
            self.skip_ws();
            if self.i >= self.end {
                return None;
            }
            let c = self.b[self.i];
            if c == b'>' {
                self.i += 1;
                return Some(false);
            }
            if c == b'/' {
                if self.b.get(self.i + 1) == Some(&b'>') {
                    self.i += 2;
                    return Some(true);
                }
                return None;
            }
            let name_start = self.i;
            while self.i < self.end {
                let c = self.b[self.i];
                if c.is_ascii_whitespace() || c == b'=' || c == b'>' || c == b'/' {
                    break;
                }
                self.i += 1;
            }
            if self.i == name_start {
                return None;
            }
            let name = &self.xml[name_start..self.i];
            self.skip_ws();
            if self.b.get(self.i) != Some(&b'=') {
                return None;
            }
            self.i += 1;
            self.skip_ws();
            let q = *self.b.get(self.i)?;
            if q != b'"' && q != b'\'' {
                return None;
            }
            self.i += 1;
            let val_start = self.i;
            while self.i < self.end && self.b[self.i] != q {
                if self.b[self.i] == b'<' {
                    return None;
                }
                self.i += 1;
            }
            if self.i >= self.end {
                return None;
            }
            let value = &self.xml[val_start..self.i];
            self.i += 1;
            f(name, value)?;
        }
    }

    /// Skips `<...>` starting at the current `<`, respecting quoted attribute values.
    /// Returns `Some(true)` if the tag was self-closing (`/>`).
    fn consume_tag(&mut self) -> Option<bool> {
        if self.b.get(self.i) != Some(&b'<') {
            return None;
        }
        self.i += 1;
        let mut prev = 0u8;
        while self.i < self.end {
            let c = self.b[self.i];
            if c == b'"' || c == b'\'' {
                let q = c;
                self.i += 1;
                loop {
                    if self.i >= self.end {
                        return None;
                    }
                    if self.b[self.i] == q {
                        break;
                    }
                    self.i += 1;
                }
                prev = q;
                self.i += 1;
                continue;
            }
            if c == b'<' {
                return None;
            }
            if c == b'>' {
                self.i += 1;
                return Some(prev == b'/');
            }
            prev = c;
            self.i += 1;
        }
        None
    }

    /// Reads element text content up to the given close tag (e.g. `</v`), consumes the close tag,
    /// and returns the entity-decoded text.
    fn read_text_until(&mut self, close: &[u8]) -> Option<Cow<'a, str>> {
        let start = self.i;
        let rel = self.xml[start..self.end].find('<')?;
        let text_end = start + rel;
        self.i = text_end;
        if !self.starts_with(close) {
            return None;
        }
        self.i += close.len();
        self.skip_ws();
        if self.b.get(self.i) != Some(&b'>') {
            return None;
        }
        self.i += 1;
        decode_entities(&self.xml[start..text_end])
    }

    /// Parses `<is>…</is>` (the `<is` prefix already consumed): concatenates the text of every
    /// `<t>` descendant, skipping any surrounding rich-text markup (`<r>`, `<rPr>`, …).
    fn parse_inline(&mut self) -> Option<Cow<'a, str>> {
        let sc = self.attrs(|_, _| Some(()))?;
        let mut buf = String::new();
        if sc {
            return Some(Cow::Owned(buf));
        }
        let mut depth = 1usize;
        loop {
            self.skip_ws();
            if self.i >= self.end {
                return None;
            }
            if self.b[self.i] != b'<' {
                return None;
            }
            if self.starts_with(b"</") {
                self.consume_tag()?;
                depth -= 1;
                if depth == 0 {
                    break;
                }
                continue;
            }
            if self.starts_with(b"<t") {
                if let Some(after) = self.b.get(self.i + 2) {
                    if is_tag_delim(*after) {
                        self.i += 2;
                        let t_sc = self.attrs(|_, _| Some(()))?;
                        if !t_sc {
                            let text = self.read_text_until(b"</t")?;
                            buf.push_str(&text);
                        }
                        continue;
                    }
                }
            }
            // Any other element inside `<is>` (rich-text runs, run properties, phonetic runs):
            // descend into it so nested `<t>` text is still collected.
            let esc = self.consume_tag()?;
            if !esc {
                depth += 1;
            }
        }
        Some(Cow::Owned(buf))
    }
}

fn parse_bool_false(v: &str) -> bool {
    let v = v.trim();
    v == "1" || v.eq_ignore_ascii_case("true")
}

impl<'a> Scanner<'a> {
    fn parse_cell(&mut self) -> Option<FastCell<'a>> {
        let mut r: Option<&'a str> = None;
        let mut s = 0i32;
        let mut t: Option<&'a str> = None;
        let mut vm: Option<&'a str> = None;
        let mut v: Option<Cow<'a, str>> = None;
        let mut inline: Option<Cow<'a, str>> = None;
        let mut v_count = 0u32;
        let mut is_count = 0u32;

        let self_closing = self.attrs(|name, value| {
            match name {
                "r" => r = Some(value),
                "s" => s = value.trim().parse::<i32>().unwrap_or(0),
                "t" => t = Some(value),
                "vm" => vm = Some(value),
                _ => {}
            }
            Some(())
        })?;

        if !self_closing {
            loop {
                self.skip_ws();
                if self.i >= self.end {
                    return None;
                }
                if self.starts_with(b"</c") {
                    self.i += 3;
                    self.skip_ws();
                    if self.b.get(self.i) != Some(&b'>') {
                        return None;
                    }
                    self.i += 1;
                    break;
                }
                if self.starts_with(b"<v") {
                    let after = *self.b.get(self.i + 2)?;
                    if !is_tag_delim(after) {
                        return None;
                    }
                    self.i += 2;
                    let sc = self.attrs(|_, _| Some(()))?;
                    v_count += 1;
                    if sc {
                        if v_count == 1 {
                            v = Some(Cow::Borrowed(""));
                        }
                    } else {
                        let text = self.read_text_until(b"</v")?;
                        if v_count == 1 {
                            v = Some(text);
                        }
                    }
                    continue;
                }
                if self.starts_with(b"<is") {
                    let after = *self.b.get(self.i + 3)?;
                    if !is_tag_delim(after) {
                        return None;
                    }
                    self.i += 3;
                    let text = self.parse_inline()?;
                    is_count += 1;
                    if is_count == 1 {
                        inline = Some(text);
                    }
                    continue;
                }
                // `<f>` (formulas) or anything unexpected → let the caller fall back to the
                // general XML path.
                return None;
            }
        }

        Some(FastCell {
            r: r?,
            s,
            t,
            vm,
            v,
            inline,
        })
    }

    fn parse_row(&mut self) -> Option<FastRow<'a>> {
        let mut r: Option<i32> = None;
        let mut ht: Option<f64> = None;
        let mut custom_height = false;
        let mut s = 0i32;
        let mut custom_format = false;
        let mut hidden = false;

        let self_closing = self.attrs(|name, value| {
            match name {
                "r" => r = Some(value.trim().parse::<i32>().ok()?),
                "ht" => ht = Some(value.trim().parse::<f64>().unwrap_or(14.5)),
                "customHeight" => custom_height = parse_bool_false(value),
                "s" => s = value.trim().parse::<i32>().unwrap_or(0),
                "customFormat" => custom_format = parse_bool_false(value),
                "hidden" => hidden = parse_bool_false(value),
                _ => {}
            }
            Some(())
        })?;

        let mut cells = Vec::new();
        if !self_closing {
            loop {
                self.skip_ws();
                if self.i >= self.end {
                    return None;
                }
                if self.starts_with(b"</row") {
                    self.i += 5;
                    self.skip_ws();
                    if self.b.get(self.i) != Some(&b'>') {
                        return None;
                    }
                    self.i += 1;
                    break;
                }
                if self.starts_with(b"<c") {
                    let after = *self.b.get(self.i + 2)?;
                    if !is_tag_delim(after) {
                        return None;
                    }
                    self.i += 2;
                    cells.push(self.parse_cell()?);
                    continue;
                }
                return None;
            }
        }

        Some(FastRow {
            r,
            ht,
            custom_height,
            s,
            custom_format,
            hidden,
            cells,
        })
    }
}

/// Scans the inner content of `<sheetData>…</sheetData>` (`xml[start..end]`).
/// Returns `None` when the content uses constructs the fast path does not handle; the caller
/// then re-parses the worksheet through the general roxmltree path.
pub(crate) fn parse_sheet_data<'a>(
    xml: &'a str,
    start: usize,
    end: usize,
) -> Option<Vec<FastRow<'a>>> {
    let b = xml.as_bytes();
    if start > end || end > b.len() {
        return None;
    }
    if !xml.is_char_boundary(start) || !xml.is_char_boundary(end) {
        return None;
    }
    let mut p = Scanner {
        xml,
        b,
        i: start,
        end,
    };
    let mut rows = Vec::new();
    loop {
        p.skip_ws();
        if p.i >= p.end {
            break;
        }
        if !p.starts_with(b"<row") {
            return None;
        }
        let after = *p.b.get(p.i + 4)?;
        if !is_tag_delim(after) {
            return None;
        }
        p.i += 4;
        rows.push(p.parse_row()?);
    }
    Some(rows)
}

/// Decodes the five XML predefined entities and numeric character references.
/// Returns `None` on a malformed reference (caller falls back to the XML parser, which reports
/// the real error).
fn decode_entities(raw: &str) -> Option<Cow<'_, str>> {
    if !raw.contains('&') {
        return Some(Cow::Borrowed(raw));
    }
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    loop {
        let Some(pos) = rest.find('&') else {
            out.push_str(rest);
            break;
        };
        out.push_str(&rest[..pos]);
        let after = &rest[pos + 1..];
        let semi = after.find(';')?;
        if semi == 0 || semi > 12 {
            return None;
        }
        let ent = &after[..semi];
        match ent {
            "amp" => out.push('&'),
            "lt" => out.push('<'),
            "gt" => out.push('>'),
            "quot" => out.push('"'),
            "apos" => out.push('\''),
            _ => {
                let code = if let Some(hex) = ent.strip_prefix("#x").or_else(|| ent.strip_prefix("#X"))
                {
                    u32::from_str_radix(hex, 16).ok()?
                } else if let Some(dec) = ent.strip_prefix('#') {
                    dec.parse::<u32>().ok()?
                } else {
                    return None;
                };
                let c = char::from_u32(code)?;
                // XML 1.0 Char production excludes NUL / most C0 controls; treating them as a
                // malformed reference falls back to the XML parser, which reports the real error.
                if matches!(c, '\u{0}'..='\u{8}' | '\u{B}' | '\u{C}' | '\u{E}'..='\u{1F}') {
                    return None;
                }
                out.push(c);
            }
        }
        rest = &after[semi + 1..];
    }
    Some(Cow::Owned(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan(xml: &str) -> Option<Vec<FastRow<'_>>> {
        let start = xml.find("<sheetData>")? + "<sheetData>".len();
        let end = xml.find("</sheetData>")?;
        parse_sheet_data(xml, start, end)
    }

    #[test]
    fn scans_rows_cells_inline_and_numbers() {
        let xml = r#"<worksheet><sheetData>
            <row r="1" spans="1:3" ht="20" customHeight="1">
                <c r="A1" s="2" t="inlineStr"><is><t>he&#108;lo &amp; 世界</t></is></c>
                <c r="B1"><v>42</v></c>
                <c r="C1" t="inlineStr"><is><t/></is></c>
            </row>
            <row r="2"><c r="A2" s="1"/><c r="B2" t="inlineStr"><is><r><rPr><b/></rPr><t>bo</t></r><r><t>ld</t></r></is></c></row>
        </sheetData></worksheet>"#;
        let rows = scan(xml).expect("fast parse");
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0].r, Some(1));
        assert_eq!(rows[0].ht, Some(20.0));
        assert!(rows[0].custom_height);
        assert_eq!(rows[0].cells.len(), 3);
        assert_eq!(rows[0].cells[0].r, "A1");
        assert_eq!(rows[0].cells[0].s, 2);
        assert_eq!(rows[0].cells[0].inline.as_deref(), Some("hello & 世界"));
        assert_eq!(rows[0].cells[1].v.as_deref(), Some("42"));
        assert!(rows[0].cells[1].t.is_none());
        assert_eq!(rows[0].cells[2].inline.as_deref(), Some(""));
        assert_eq!(rows[1].cells[0].s, 1);
        assert!(rows[1].cells[0].v.is_none());
        assert_eq!(rows[1].cells[1].inline.as_deref(), Some("bold"));
    }

    #[test]
    fn formula_or_unknown_construct_falls_back() {
        let with_formula = r#"<worksheet><sheetData><row r="1"><c r="A1"><f>1+1</f><v>2</v></c></row></sheetData></worksheet>"#;
        assert!(scan(with_formula).is_none());
        let unknown_tag = r#"<worksheet><sheetData><row r="1"><extLst/></row></sheetData></worksheet>"#;
        assert!(scan(unknown_tag).is_none());
    }

    #[test]
    fn malformed_entity_falls_back() {
        let bad = r#"<worksheet><sheetData><row r="1"><c r="A1" t="inlineStr"><is><t>a&b</t></is></c></row></sheetData></worksheet>"#;
        assert!(scan(bad).is_none());
        let nul = r#"<worksheet><sheetData><row r="1"><c r="A1" t="inlineStr"><is><t>&#0;</t></is></c></row></sheetData></worksheet>"#;
        assert!(scan(nul).is_none());
    }
}
