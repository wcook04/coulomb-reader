#!/usr/bin/env python3
"""Give the added statements and formulas of a text the numbers that they have in the detailed version: renumber.py FOLDER (a copy of the parts of either text).

In the detailed version the added statements after Lemma 4.2 are 4.2a, 4.2b, ... The funnel edition keeps only some of them. \\setcounter before each makes the letters agree.
A numbered formula that the paper does not have gets a tag, so that every formula after it keeps the paper's number.
"""
import pathlib, re, sys
ADDED = {"eq:zh": "4a", "eq:root-model": "11a", "eq:degree-branch": "22a", "eq:f0-symmetric": "22b"}
E = pathlib.Path(__file__).resolve().parent.parent/"edition"; letter, k = {}, 0
OWN = "theorem|lemma|corollary|proposition|conjecture|definition|construction|example|remark"
for f in sorted((E/"sections/parts").glob("*.tex")):
    t = re.sub(r"(?<!\\)%.*", "", f.read_text())
    for m in re.finditer(r"\\section\{|\\begin\{(x?)("+OWN+r")\}(?:\[(?:[^\[\]]|\[[^\]]*\])*\])?(?:\\label\{([^}]*)\})?", t):
        if m[0].startswith("\\section") or not m[1]: k = 0
        else:
            k += 1
            if m[3]: letter[m[3]] = k
for f in pathlib.Path(sys.argv[1]).glob("*.tex"):
    t = f.read_text()
    def put(m):
        l = re.match(r"(?:\[(?:[^\[\]]|\[[^\]]*\])*\])?(?:\\label\{([^}]*)\})?", t[m.end():])
        return (f"\\setcounter{{xstatement}}{{{letter[l[1]]-1}}}" if l and l[1] in letter else "")+m[0]
    t = re.sub(r"\\begin\{x(?:"+OWN+r")\}", put, t)
    for lab, n in ADDED.items(): t = t.replace(f"\\begin{{equation}}\\label{{{lab}}}", f"\\begin{{equation}}\\tag{{{n}}}\\label{{{lab}}}")
    f.write_text(t)
