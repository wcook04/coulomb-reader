"""Turn the TeX into the text of the reader.

    python3 tools/text.py original        paper/original/main.tex  ->  web/public/data/original.json, web/public/figures/original
    python3 tools/text.py funnel         edition/                 ->  web/public/data/funnel.json, web/content/changes.json
    python3 tools/text.py funnel 3       only edition/sections/3.tex: finds the mistakes in it and writes nothing
    python3 tools/text.py check           compares both texts, word by word, with the PDFs
    python3 tools/text.py list original   prints every passage in one line
    python3 tools/text.py tex FOLDER      writes the references and the list of changes for the PDF (called by tools/pdf.sh)

One scan of the TeX takes out what has a meaning for the reader (formulas, references, statements, figures, lists, passages) and leaves a marker
in its place, a link \\href{z:12}{}. Pandoc reads the prose that is left, and `Walk` puts the two together again. A command that neither
knows is a mistake, and all mistakes are printed with their file and line. The form of the output is in web/src/types.ts.

What the HTML holds: <p>, <ol class="lst"> with <span class="mk">(1)</span>, <span class="eq"> for a display with its number in
<span class="eq-n">, <span class="katex" data-tex="...">, <a class="ref" href="#/3.5-2">Theorem 3.11</a>, <span class="cites">[<a class="ref"
href="#/ref-10">10</a>, Section 6]</span>, <em class="proof-head">, <strong class="step">, <span class="qed">, <span class="panel">(a) ...</span> in a
caption, <p class="fn"> for a footnote, <div class="tbl"><table>. A drawing whose name ends in .png is that file; any other is NAME.svg.
"""
import bisect
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER, EDITION, WEB = ROOT / "paper/original", ROOT / "edition", ROOT / "web"
DATA, FIGURES = WEB / "public/data", WEB / "public/figures"
KINDS = "theorem lemma corollary proposition definition example remark conjecture construction".split()
CHANGE = ["same", "reworded", "correction", "added step", "definition added", "example added", "figure redrawn", "moved", "reference made exact"]
# In the authors' text a list or paragraph that goes on with a sentence stays with it up to this many words.
LONG = 150
NAMED = r"(?:Theorems?|Thm\.|Lemmas?|Propositions?|Props?\.?|Definitions?|Defs?\.|Corollar(?:y|ies)|Conjectures?|Examples?|Remarks?|[Ss]ections?|Figures?|Eqs?\.?|Equations?|item|Step)"

errors: list[str] = []


def stop():
    if errors:
        print("\n".join(errors[:60]) + (f"\n... and {len(errors) - 60} more" if len(errors) > 60 else ""), file=sys.stderr)
        sys.exit(f"{len(errors)} mistake{'s' if len(errors) > 1 else ''}; nothing was written")


def group(s, i, open_="{", close="}"):
    """The text between the bracket at s[i] and the one that closes it, and the place after it."""
    depth, j = 0, i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "%" and (k := s.find("\n", j)) > 0:
            j = k
            continue
        if c == open_ and (open_ == "{" or depth == 0):
            depth += 1
        elif c == "{" and open_ != "{":
            j = group(s, j)[1]
            continue
        elif c == close:
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError(f"no {close} closes {s[i:i + 60]!r}")


def macros_of(tex):
    """The authors' macros for KaTeX, from \\def, \\newcommand and \\DeclareMathOperator at the start of a line."""
    out = {}
    for m in re.finditer(r"^\\(?:def\s*(\\[A-Za-z]+)((?:#\d)*)|(?:re)?newcommand\*?\{?(\\[A-Za-z]+)\}?(?:\[\d\])?|DeclareMathOperator(\*?)\{(\\[A-Za-z]+)\})\s*(?=\{)", tex, re.M):
        body = group(tex, m.end())[0]
        if m[5]:
            out[m[5]] = rf"\operatorname{m[4]}{{{body}}}"
        else:
            out[m[1] or m[3]] = body
    return {**out, r"\mbox": r"\text{#1}", r"\bigtimes": r"\mathop{\vcenter{\Large\times}}\limits", r"\qed": r"\square"}


def plain(tex):
    """The TeX without its comments, each kept line with its number. A line with nothing but a comment is no empty line."""
    out, skip = [], False
    for n, line in tex:
        if skip:
            skip = r"\end{comment}" not in line
            continue
        if line.lstrip().startswith("%"):
            continue
        if r"\begin{comment}" in line:
            skip = r"\end{comment}" not in line
            continue
        out.append((n, re.sub(r"(?<!\\)%.*", "", line)))
    return out


class Scan:
    """The TeX with its markers. `marks[k]` is what \\href{z:k}{} stands for."""

    def __init__(self, tex, where):
        lines = plain(tex)
        self.numbers = [n for n, _ in lines]
        self.starts, at = [], 0
        for _, t in lines:
            self.starts.append(at)
            at += len(t) + 1
        self.src, self.where, self.marks, self.drawings = "\n".join(t for _, t in lines), where, [], []
        self.out = self.run(0, len(self.src))

    def line(self, i):
        return self.numbers[bisect.bisect_right(self.starts, i) - 1] if self.numbers else 0

    def wrong(self, i, words):
        errors.append(f"{self.where(self.line(i))}: {words}")

    def mark(self, *what):
        self.marks.append(what)
        return rf"\href{{z:{len(self.marks) - 1}}}{{}}"

    def blank_before(self, i):
        return re.search(r"\n[ \t]*\n\s*\Z|\A\s*\Z", self.src[max(0, i - 200):i]) is not None

    def blank_after(self, i):
        return re.match(r"[ \t]*(?:\n[ \t]*\n|\n?\s*\Z)", self.src[i:]) is not None

    def maths(self, i, tex, display, numbered=False):
        a, b = self.line(i), self.line(min(len(self.src) - 1, i + len(tex) + 2))
        labels = re.findall(r"\\label\{([^}]*)\}", tex)
        if numbered and (tag := re.search(r"\\tag\{([^}]*)\}", tex)):
            numbered = tag[1]  # the number that the text gives, for a formula which the paper does not have
        tex = re.sub(r"\\label\{[^}]*\}|\\tag\{[^}]*\}|\\nonumber|\\notag", "", tex).strip()
        if m := re.search(r"\\begin\{(tikzcd|tikzpicture)\}.*\\end\{\1\}", tex, re.S):
            rest = (tex[:m.start()] + tex[m.end():]).strip()
            if rest.strip("."):
                self.wrong(i, f"a display holds a diagram and also {rest!r}")
            self.drawings.append((None, m[0]))
            return self.mark("picture", len(self.drawings) - 1, a, b, numbered, labels, tex)
        if m := re.fullmatch(r"\\shown\{([\w-]+)\}", tex):  # a drawing of the edition without a number, inside the text
            self.drawings.append((None, m[0]))
            return self.mark("picture", len(self.drawings) - 1, a, b, numbered, labels, tex)
        if tex == r"\qed":
            return self.mark("qed")
        if not tex:
            self.wrong(i, "an empty formula")
        return self.mark("math", tex, display, a, b, numbered, labels)

    def figure(self, i, inner, added=False):
        """The drawings, captions and labels of a figure."""
        panels, caption, label, base = [], "", None, i
        # A figure that stands out of the order of the paper names the number before its own: \setcounter{figure}{12}.
        after = re.search(r"\\setcounter\{figure\}\{(\d+)\}", inner)

        def parts(s):
            c = re.search(r"\\caption\s*\{", s)
            cap = group(s, c.end() - 1)[0] if c else ""
            rest = s[:c.start()] + s[c.end() + len(cap) + 1:] if c else s
            lab = re.search(r"\\label\{([^}]*)\}", s)
            return cap, lab and lab[1], re.sub(r"\\label\{[^}]*\}", "", rest)
        whole, subs = inner, []
        for m in re.finditer(r"\\begin\{subfigure\}(?:\[\w*\])?\{[^}]*\}(.*?)\\end\{subfigure\}", inner, re.S):
            subs.append(parts(m[1]))
            whole = whole.replace(m[0], "")
        caption, label, rest = parts(whole)
        if not caption:
            self.wrong(i, "a figure without a caption")
        if not subs:
            found = re.findall(r"\\drawing\{([^}]*)\}|(\\includegraphics|\\begin\{tikzpicture\})", rest)
            if len(found) > 1:
                subs = [("", None, rf"\drawing{{{f[0]}}}") for f in found]
        slug = lambda s: re.sub(r"[^a-z0-9]+", "-", re.sub(r"^fig:\s*", "", s).lower()).strip("-")
        for k, (cap, lab, body) in enumerate(subs or [("", None, rest)]):
            letter = chr(97 + k) if subs else None
            if m := re.search(r"\\drawing\{([^}]*)\}", body):
                name = m[1]
            elif m := re.search(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]*)\}", body):
                name = "original/" + re.sub(r"[^\w.]+", "-", m[1])
                self.drawings.append((name, PAPER / m[1]))
            elif m := re.search(r"\\begin\{tikzpicture\}.*\\end\{tikzpicture\}", body, re.S):
                name = "original/" + (slug(lab) if lab else slug(label or "figure") + (f"-{letter}" if letter else ""))
                self.drawings.append((name, m[0]))
            else:
                self.wrong(i, "a figure without a drawing")
                name = ""
            panels.append((name, letter, cap, lab))
        start = self.src.find(caption, base) if caption else base
        text = self.run(start, start + len(caption)) if caption else ""
        for name, letter, cap, lab in panels:
            if cap:
                at = self.src.find(cap, base)
                text += f"\n\n{self.mark('panel', letter)}{self.run(at, at + len(cap))}"
        end = self.line(i + len(inner))
        return f"\n\n\\begin{{center}}{self.mark('figure', label, panels, self.line(i), end, added, after and int(after[1]))}\n\n{text}\n\n\\end{{center}}\n\n"

    def run(self, i, end):
        s, out, depth, tables = self.src, [], 0, 0
        top = i == 0
        while i < end:
            c = s[i]
            if c == "\n":
                a = s.rfind("\n", 0, i) + 1
                text = s[a:i].strip()
                # Where the line is, for `lines`. Not inside braces or a table, nor where the marker would make a paragraph of its own.
                if top and depth == 0 and not tables and text and not re.fullmatch(r"(\\(begin|end|label|section|subsection|subsubsection|setcounter|title|author)\*?(\[[^\]]*\]|\{[^}]*\})+\s*)+", text):
                    out.append(self.mark("line", self.line(i)))
                out.append("\n")
                i += 1
            elif c == "$":
                d = 2 if s.startswith("$$", i) else 1
                j, level = i + d, 0
                while j < end and (level or not s.startswith("$" * d, j)):
                    level += (s[j] == "{") - (s[j] == "}")
                    j += 2 if s[j] == "\\" else 1
                if j >= end or "\n\n" in s[i:j]:
                    self.wrong(i, "a formula that does not end")
                    return "".join(out)
                out.append(self.maths(i, s[i + d:j], d == 2))
                i = j + d
            elif c == "\\":
                m = re.compile(r"\\([A-Za-z]+)(\*?)").match(s, i)
                if not m:
                    if s[i + 1] in "[(":
                        j = s.index("\\]" if s[i + 1] == "[" else "\\)", i)
                        out.append(self.maths(i, s[i + 2:j], s[i + 1] == "["))
                        i = j + 2
                    else:
                        out.append(s[i:i + 2])
                        i += 2
                    continue
                name, j = m[1], m.end()
                try:
                    if name in ("ref", "eqref", "label", "psg", "step", "full"):
                        begins, j = group(s, j, "[", "]") if name == "full" and s[j] == "[" else ("", j)
                        a, j = group(s, j)
                        out.append(self.step(i, a) if name == "step" else self.mark("close", f'<span class="full"{f' data-from="{begins.strip()}"' if begins else ""}>') + self.run(j - 1 - len(a), j - 1) + self.mark("close", "</span>") if name == "full" else "\n\n" + self.mark(name, a.strip(), self.line(i)) + "\n\n" if name == "psg" else self.mark(name, a if name == "label" else a, self.line(i)))
                    elif name == "cite":
                        note = ""
                        if s[j] == "[":
                            k = j
                            note, j = group(s, j, "[", "]")
                            note = self.run(k + 1, k + 1 + len(note))
                        a, j = group(s, j)
                        out.append(self.mark("cite", [k.strip() for k in a.split(",")], self.line(i)) + (note and ", " + note) + self.mark("close", "]</span>"))
                    elif name == "begin":
                        env, j = group(s, j)
                        j, text = self.environment(i, env, j)
                        tables += env.startswith("tabular")
                        out.append(text)
                    elif name == "end":
                        env, j = group(s, j)
                        tables -= env.startswith("tabular")
                        if env in KINDS or env[1:] in KINDS or env in ("proof", "table"):
                            out.append(f"{self.mark('line', self.line(i))}\n\n\\end{{center}}\n\n")
                        elif env in ("enumerate", "itemize"):
                            out.append(f"\\end{{{env}}}\n\n" + ("" if self.blank_after(j) else self.mark("more") + ("\n\n" if s[j:].lstrip().startswith("\\") else "")))
                        elif env in ("abstract", "credit", "center"):
                            out.append("\n\n")
                        else:
                            out.append(s[i:j])
                    elif name in ("noindent", "newpage", "clearpage", "maketitle", "tableofcontents", "centering", "toprule", "midrule", "bottomrule", "small", "medskip", "smallskip", "bigskip", "newblock", "references", "listofchanges"):
                        j = re.compile(r"\{\}|\s*").match(s, j).end() if name != "noindent" else j
                    elif name == "webonly":
                        at = s.index("{", i) + 1
                        a, j = group(s, j)
                        out.append(self.run(at, at + len(a)))
                    elif name == "pdfonly":
                        j = group(s, j)[1]
                    elif name == "addtocounter":  # numbers of formulas that the paper has and this text writes without them
                        what, j = group(s, j)
                        n, j = group(s, j)
                        out.append(self.mark("skip", int(n) if what == "equation" else 0))
                    elif name in ("title", "author", "credit", "bibliographystyle", "bibliography", "setcounter", "vspace", "input"):
                        while j < len(s) and s[j] == "{":
                            j = group(s, j)[1]
                    else:
                        j = m.end()
                        out.append(s[i:j])
                except (ValueError, IndexError) as e:
                    self.wrong(i, str(e))
                    return "".join(out)
                i = j
            else:
                depth += (c == "{") - (c == "}")
                out.append(c)
                i += 1
        return "".join(out)

    def step(self, i, a):
        at = self.src.index(a, i)
        return self.mark("step") + self.run(at, at + len(a)) + self.mark("close", ".</strong> ")

    def environment(self, i, env, j):
        s = self.src
        star = env.rstrip("*")
        if star in ("equation", "eqnarray", "align", "gather", "multline"):
            end = s.index(f"\\end{{{env}}}", j)
            tex = s[j:end]
            if star != "equation":
                if star == env:
                    self.wrong(i, f"{env}: use equation with aligned inside, or {env}*")
                env_, spec = {"eqnarray": ("array", "{rcl}"), "align": ("aligned", ""), "gather": ("gathered", ""), "multline": ("gathered", "")}[star]
                tex = f"\\begin{{{env_}}}{spec}{tex}\\end{{{env_}}}"
            return end + len(env) + 6, self.maths(i, tex, True, env == "equation")
        if env in ("figure", "xfigure"):
            j = re.compile(r"\s*(?:\[\w+!?\])?").match(s, j).end()
            end = s.index(f"\\end{{{env}}}", j)
            return end + len(env) + 6, self.figure(i, s[j:end], env == "xfigure")
        if env in KINDS or env[1:] in KINDS and env[0] == "x" or env == "proof":
            name, k = "", re.compile(r"\s*").match(s, j).end()
            if s[k:k + 1] == "[":
                note, j = group(s, k, "[", "]")
                name = f"\\begin{{center}}{self.mark('name')}{self.run(k + 1, k + 1 + len(note))}\n\n\\end{{center}}\n\n"
            # \setcounter{xstatement}{2} before an added statement gives it the letter c.
            letter = re.search(r"\\setcounter\{xstatement\}\{(\d+)\}\s*$", s[max(0, i - 80):i])
            return j, f"\n\n\\begin{{center}}{self.mark('open', env, self.line(i), letter and int(letter[1]))}\n\n{name}"
        if env in ("enumerate", "itemize"):
            style, start = ("1." if env == "enumerate" else "•"), 1
            if s[j] == "[":
                style, j = group(s, j, "[", "]")
                style = re.sub(r"^label=|[{}]|,.*", "", style)
                for a, b in ((r"\roman*", "i"), (r"\arabic*", "1"), (r"\alph*", "a"), (r"\Alph*", "A")):
                    style = style.replace(a, b)
            if m := re.compile(r"\s*\\setcounter\{enumi\}\{(-?\d+)\}").match(s, j):
                start, j = int(m[1]) + 1, m.end()
            return j, f"\n\n{self.mark('list', style, start, not self.blank_before(i))}\n\n\\begin{{{env}}}"
        if env in ("abstract", "credit"):
            return j, "\n\n"
        if env == "center" and "\\begin{tabular" in s[j:s.index("\\end{center}", j)]:
            return j, "\n\n"
        if env == "center":
            return s.index("\\end{center}", j) + 12, ""
        if env == "table":
            return re.compile(r"(?:\[\w+!?\])?").match(s, j).end(), "\n\n\\begin{center}" + self.mark("table") + "\n\n"
        if env.startswith("tabular") or env in ("quote",):
            return j, f"\\begin{{{env}}}"
        self.wrong(i, f"the environment {env} is not known here")
        return j, ""


def roman(n):
    return "".join(r * (n // v % w) for r, v, w in (("x", 10, 9), )) + ["", "i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix"][n % 10]


def numeral(style, n):
    """The mark of the n-th item in a list whose first item is marked like `style`."""
    for a, f in (("i", roman), ("1", str), ("a", lambda k: chr(96 + k)), ("A", lambda k: chr(64 + k))):
        if a in style:
            return style.replace(a, f(n), 1)
    return style


def own_id(pid):
    """The passages of sections/0.tex are 0-1, 0-2 there, and abstract-1, abstract-2 on the page."""
    return re.sub(r"^0-", "abstract-", pid)


def words(s):
    """How many words a piece of HTML has, a formula counting as one."""
    return len(re.sub(r"<[^>]*>", "", s).split())


class Walk:
    """Reads pandoc's tree of the text that Scan has marked, and makes the passages."""

    def __init__(self, scan, version, first=0, cites=None, letters=False):
        self.scan, self.version, self.cites, self.own = scan, version, cites, version == "funnel"
        self.sections, self.labels = [], {}
        self.count = {"sec": first, "sub": 0, "subsub": 0, "stat": 0, "extra": 0, "eq": 0, "fig": 0, "xfig": 0}
        self.maths, self.notes = [], []
        self.cur, self.psg, self.style, self.more, self.steps, self.last = None, None, None, False, 0, ""
        self.open = []  # the statement or proof that the walk is inside
        self.at = 0
        done = subprocess.run(["pandoc", "-f", "latex+raw_tex-auto_identifiers", "-t", "json"], input=scan.out, capture_output=True, text=True)
        if done.returncode:
            # The last line of the source that was marked before the place where pandoc stopped.
            at = re.search(r"line (\d+)", done.stderr)
            before = "\n".join(scan.out.split("\n")[:int(at[1])]) if at else scan.out
            place = {"line": 1, "psg": 2, "open": 2, "math": 3, "picture": 2, "cite": 2, "figure": 3}
            marks = [scan.marks[int(n)] for n in re.findall(r"\\href\{z:(\d+)\}", before)]
            line = next((m[place[m[0]]] for m in reversed(marks) if m[0] in place), 1)
            errors.append(f"{scan.where(line)}: pandoc cannot read the TeX at this line or soon after it: {' '.join(done.stderr.split())[:200]}")
            stop()
        self.blocks(json.loads(done.stdout)["blocks"])
        self.close()

    def wrong(self, words, line=None):
        errors.append(f"{self.scan.where(line or self.at)}: {words}")

    # ---- Passages ----

    def section(self, title, level, plain):
        self.close()
        self.open = []
        c = self.count
        if plain:
            sid = "abstract" if title == "Abstract" else "ref"
            self.sections.append({"id": sid, "title": title, "level": 2, "passages": []})
            return
        key = ("sec", "sub", "subsub")[level - 1]
        c[key] += 1
        for k in ("sub", "subsub")[level - 1:]:
            c[k] = 0
        if level == 1:
            c["stat"] = c["extra"] = 0
        n = ".".join(str(c[k]) for k in ("sec", "sub", "subsub")[:level])
        self.sections.append({"id": n, "number": n, "title": title, "level": level + 1, "passages": []})

    def new(self, kind, line, **more):
        self.close()
        if not self.sections:
            self.section("Abstract", 1, True)
        sec = self.sections[-1]
        expected = f"{'o' if not self.own and sec['id'] != 'ref' else ''}{sec['id']}-{len(sec['passages']) + 1 + sec.get('off', 0)}"
        pid = expected
        if self.own and sec["id"] != "ref":
            if self.psg is None:
                self.wrong(f"no \\psg stands before this {more.get('what', kind) if kind != 'text' else 'paragraph'} (it would be {expected})", line)
            elif self.psg != expected:
                self.wrong(f"\\psg{{{self.psg}}} should be \\psg{{{expected}}}", line)
                # The passages after it are counted from it, so that one slip gives one message.
                place, _, k = self.psg.rpartition("-")
                if place == sec["id"] and k.isdigit():
                    sec["off"], pid = int(k) - len(sec["passages"]) - 1, self.psg
            self.psg = None
        self.cur = {"id": pid, "kind": kind, **more, "html": "", "lines": [line, line]}
        sec["passages"].append(self.cur)
        self.notes, self.last = [], ""
        return self.cur

    def close(self):
        if self.cur:
            for k, t in self.notes:
                self.cur["html"] += f'<p class="fn"><sup>{k}</sup> {t}</p>'
            self.notes = []
        self.cur = None

    def reach(self, *lines):
        self.at = max(lines)
        if self.cur:
            a, b = self.cur["lines"]
            self.cur["lines"] = [min(a, *lines), max(b, *lines)]

    def lines_in(self, x):
        """The lines of the TeX that a piece of the tree has."""
        out = []
        if isinstance(x, dict):
            if x.get("t") == "Link" and x["c"][2][0].startswith("z:"):
                m = self.scan.marks[int(x["c"][2][0][2:])]
                out += {"line": m[1:2], "math": m[3:5], "picture": m[2:4], "open": m[2:3]}.get(m[0], ())
            x = list(x.values())
        if isinstance(x, list):
            for y in x:
                out += self.lines_in(y)
        return out

    def text(self, inlines):
        """A paragraph outside the lists: it begins a passage, or goes on with one."""
        lines = self.lines_in(inlines)
        self.at = min(lines, default=self.at)
        # A marker that stands alone.
        lone = [self.scan.marks[int(x["c"][2][0][2:])] for x in inlines if x["t"] == "Link" and x["c"][2][0].startswith("z:")] if all(x["t"] in ("Link", "Space", "SoftBreak") for x in inlines) else []
        if lone and all(m[0] in ("psg", "list", "more", "line", "label", "name", "table") for m in lone):
            for m in lone:
                if m[0] == "psg":
                    if self.psg is not None:
                        self.wrong(f"nothing follows \\psg{{{self.psg}}}")
                    self.close()
                    self.psg, self.at = own_id(m[1]), m[2]
                elif m[0] == "list":
                    self.style = m[1:]
                elif m[0] == "more":
                    self.more = True
                elif m[0] == "label":
                    self.label(m[1])
                elif m[0] == "line":
                    self.reach(m[1])
            return
        env = self.open[-1] if self.open else None
        if env and env["kind"] == "statement":
            if self.cur is None:
                self.wrong("a \\psg or a figure stands inside a statement: put it before or after", min(lines, default=self.at))
                self.cur, self.psg = env["p"], None
            h = self.inline(inlines)
            if h.strip():
                self.cur["html"] += f"<p>{h.strip()}</p>"
            self.reach(*(lines or [self.at]))
            return
        first = next((x for x in inlines if not (x["t"] in ("Space", "SoftBreak") or x["t"] == "Link" and x["c"][2][0].startswith("z:") and self.scan.marks[int(x["c"][2][0][2:])][0] in ("line", "label", "more"))), None)
        if first is None:
            return
        mark = self.scan.marks[int(first["c"][2][0][2:])] if first["t"] == "Link" and first["c"][2][0].startswith("z:") else None
        if any(x["t"] == "Link" and x["c"][2][0].startswith("z:") and self.scan.marks[int(x["c"][2][0][2:])][0] == "more" for x in inlines):
            self.more = True
        shown = mark is not None and (mark[0] == "picture" or mark[0] == "math" and mark[2])
        lower = first["t"] == "Str" and first["c"][0].islower()
        goes_on = self.cur is not None and self.cur["kind"] in ("text", "proof") and self.psg is None and (shown or lower or self.more and (self.own or words(self.cur["html"]) < LONG))
        self.more = False
        if not goes_on:
            line = min(lines, default=self.at)
            head = ""
            if env:
                if not env.get("begun"):
                    line, head, env["begun"] = env["line"], f'<em class="proof-head">{env["name"] or "Proof"}.</em> ', True
                    self.steps = 0
                self.new("proof", line, **({"proves": env["proves"]} if env.get("proves") else {}))
            else:
                self.new("text", line)
            body = self.inline(inlines).strip()
            self.cur["html"] += f"<p>{head}{body}</p>"
        else:
            self.cur["html"] += f"<p>{self.inline(inlines).strip()}</p>"
        self.reach(*(lines or [self.at]))

    def items(self, block):
        style, start, joined = self.style or ("•", 1, True)
        self.style = None
        items = block["c"][1] if block["t"] == "OrderedList" else block["c"]
        lines = self.lines_in(items)
        inside = self.open and self.open[-1]["kind"] == "statement" or self.listing
        made = []
        self.listing += 1
        held = self.cur
        for k, item in enumerate(items):
            mark = numeral(style, start + k)
            self.item = (mark, len(made))
            h = ""
            for b in item:
                if b["t"] in ("Para", "Plain"):
                    t = self.inline(b["c"]).strip()
                    lone = re.sub(r"\x01\d+\x01|<[^>]*>|\s", "", t) == "" and not re.search(r"\x01|<", t)
                    if any(x["t"] == "Link" and x["c"][2][0].startswith("z:") and self.scan.marks[int(x["c"][2][0][2:])][0] == "list" for x in b["c"]):
                        self.style = next(self.scan.marks[int(x["c"][2][0][2:])] for x in b["c"] if x["t"] == "Link" and self.scan.marks[int(x["c"][2][0][2:])][0] == "list")[1:]
                    if t and not lone:
                        h += f"<p>{t}</p>"
                elif b["t"] in ("OrderedList", "BulletList"):
                    h += self.items(b)
                else:
                    self.wrong(f"a {b['t']} inside a list")
            made.append((f'<li><span class="mk">{html.escape(mark)}</span><div>{h}</div></li>', self.lines_in(item)))
        self.listing -= 1
        self.item = None
        wrap = lambda xs: f'<ol class="lst">{"".join(x for x, _ in xs)}</ol>'
        if self.listing or inside:
            if not self.listing:
                self.cur["html"] += wrap(made)
                self.reach(*(lines or [self.at]))
            self.cur = held
            return wrap(made)
        size = sum(words(x) for x, _ in made)
        joins = held is not None and self.psg is None and (self.own or size <= LONG - 20 and (joined or words(held["html"]) < 60))
        if joins:
            held["html"] += wrap(made)
            self.reach(*(lines or [self.at]))
            for lab in self.waiting:
                self.labels[lab] = (*self.labels[lab][:1], held["id"], "item")
        else:
            # A long list is several passages, each with whole items.
            env = self.open[-1] if self.open else None
            part, parts = [], []
            for m in made:
                if part and not self.own and sum(words(x) for x, _ in part) + words(m[0]) > LONG:
                    parts.append(part)
                    part = []
                part.append(m)
            for part in [*parts, part]:
                ls = [n for _, l in part for n in l] or [self.at]
                self.new("proof" if env else "text", min(ls), **({"proves": env["proves"]} if env and env.get("proves") else {}))
                self.cur["html"] = wrap(part)
                self.reach(*ls)
                for lab in self.waiting:
                    if self.labels[lab][1] is None and f'data-label="{html.escape(lab)}"' in self.cur["html"]:
                        self.labels[lab] = (self.labels[lab][0], self.cur["id"], "item")
        self.waiting = []
        return ""

    listing, item = 0, None
    waiting: list = []

    def label(self, name):
        c = self.count
        if name in self.labels:
            self.wrong(f"the label {name} is given twice")
        if self.item:
            self.labels[name] = (re.sub(r"[().]", "", self.item[0]), self.cur["id"] if self.cur and self.open and self.open[-1]["kind"] == "statement" else None, "item")
            self.waiting = [*self.waiting, name]
            return
        env = self.open[-1] if self.open else None
        if env and env["kind"] == "statement":
            self.labels[name] = (self.cur["n"], self.cur["id"], "statement")
            self.cur.setdefault("label", name)
        elif self.sections:
            self.labels[name] = (self.sections[-1].get("number", ""), None if not self.cur else self.cur["id"], "section", len(self.sections) - 1)

    def blocks(self, bs):
        for b in bs:
            t, c = b["t"], b.get("c")
            if t in ("Para", "Plain"):
                self.text(c)
            elif t == "Header":
                level, attr, inl = c
                title = self.inline(inl).strip()
                if level > 3:
                    self.wrong(f"a heading below subsubsection: {title}")
                self.section(title, min(level, 3), "unnumbered" in attr[1])
            elif t in ("OrderedList", "BulletList"):
                self.items(b)
            elif t == "Div":
                self.div(c[1])
            elif t == "BlockQuote":
                self.blocks(c)
            elif t == "Table":
                self.table(c)
            elif t == "RawBlock":
                self.wrong(f"this command is not known here: {c[1][:80]}")
            elif t != "Null":
                self.wrong(f"pandoc's {t} is not known here")

    def div(self, bs):
        """An environment. Its first paragraph is the marker that says which."""
        first = bs[0]["c"] if bs and bs[0]["t"] in ("Para", "Plain") else []
        m = self.scan.marks[int(first[0]["c"][2][0][2:])] if first and first[0]["t"] == "Link" and first[0]["c"][2][0].startswith("z:") else None
        if m is None:
            return self.blocks(bs)
        rest = bs[1:]
        if m[0] == "figure":
            return self.figure(m, rest)
        if m[0] == "table":
            return self.blocks(rest)
        if m[0] == "work":
            p = self.new("ref", 0, n=str(m[2]), label=m[1])
            p["html"] = self.inline([x for b in rest for x in [*b["c"], {"t": "Space"}]]).strip()
            return None
        if m[0] != "open":
            self.wrong(f"\\{m[0]} stands inside an environment such as center: put it before", next(iter(m[2:3]), None))
            return None
        env, line = m[1], m[2]
        self.at = line
        name = ""
        if rest and rest[0]["t"] == "Div":
            name = self.inline(rest[0]["c"][1][0]["c"][1:]).strip()
            rest = rest[1:]
        if env == "proof":
            # A proof belongs to the statement that it names, or else to the one before it.
            named = re.search(r"\x02([^|\x02]*)\|", name)
            before = next((p for s in reversed(self.sections) for p in reversed(s["passages"]) if p["kind"] == "statement"), None)
            self.close()
            self.open.append({"kind": "proof", "line": line, "name": name, "proves": named[1] if named else before and before.get("label")})
            self.blocks(rest)
            # The square goes to the last paragraph of the proof, also where a figure comes after it.
            last = next((p for s in reversed(self.sections) for p in reversed(s["passages"]) if p["kind"] != "figure"), None)
            if last and '<span class="qed">' not in last["html"]:
                last["html"] = re.sub(r"</p>$", '<span class="qed">∎</span></p>', last["html"]) if last["html"].endswith("</p>") else last["html"] + '<p><span class="qed">∎</span></p>'
        else:
            c = self.count
            if env not in KINDS:
                env = env[1:]
                c["extra"] = (c["extra"] if m[3] is None else m[3]) + 1
                n = f"{c['sec']}.{c['stat']}{chr(96 + c['extra'])}"
            else:
                c["stat"] += 1
                c["extra"] = 0
                n = f"{c['sec']}.{c['stat']}"
            self.new("statement", line, what=env.capitalize(), n=n, **({"name": name} if name else {}))
            self.open.append({"kind": "statement", "p": self.cur})
            self.blocks(rest)
        self.open.pop()
        self.close()
        return None

    def figure(self, m, rest):
        _, label, panels, a, b, added, after = m
        # An added figure is 1a, 1b after the authors' Figure 1.
        self.count["xfig"] = self.count["xfig"] + 1 if added else 0
        self.count["fig"] = (self.count["fig"] if after is None else after) + (not added)
        n = str(self.count["fig"]) + (chr(96 + self.count["xfig"]) if added else "")
        held, env = self.cur, self.open
        self.open = []
        p = self.new("figure", a, what="Figure", n=n, **({"label": label} if label else {}))
        p["drawings"] = [{"name": name, **({"letter": letter} if letter else {})} for name, letter, _, _ in panels]
        for x in rest:
            t = self.inline(x["c"]).strip()
            p["html"] += t if not p["html"] else f' <span class="panel">{t}</span>'
        self.reach(a, b)
        if label:
            self.labels[label] = (n, p["id"], "figure")
        for _, letter, _, lab in panels:
            if lab:
                self.labels[lab] = (n + letter, p["id"], "figure")
        self.close()
        self.open = env
        if held and self.own is False:
            self.more = False

    def table(self, c):
        """A table of the edition. Its columns stand on the left."""
        def row(cells, tag):
            return "<tr>" + "".join(f"<{tag}>{' '.join(self.inline(b['c']) for b in cell[4]).strip()}</{tag}>" for cell in cells) + "</tr>"
        head = "".join(row(r[1], "th") for r in c[3][1])
        body = "".join(row(r[1], "td") for part in c[4] for r in [*part[2], *part[3]])
        if self.cur is None or self.psg is not None:
            self.new("text", self.at)
        many = " tbl--many" if len(c[2]) > 4 else ""
        self.cur["html"] += f'<div class="tbl{many}"><table>{f"<thead>{head}</thead>" if head else ""}<tbody>{body}</tbody></table></div>'

    # ---- What stands in a line ----

    def inline(self, xs):
        out = []
        for x in xs:
            t, c = x["t"], x.get("c")
            if t == "Str":
                # TeX prints a straight double mark as a closing one.
                out.append(html.escape(re.sub(r'(^|[\s(\[])"(?=\S)', r"\1“", c).replace('"', "”"), quote=False))
            elif t in ("Space", "SoftBreak"):
                out.append(" ")
            elif t == "LineBreak":
                out.append("<br>")
            elif t in ("Emph", "Strong", "Superscript", "Subscript"):
                tag = {"Emph": "em", "Strong": "strong", "Superscript": "sup", "Subscript": "sub"}[t]
                out.append(f"<{tag}>{self.inline(c)}</{tag}>")
            elif t == "Quoted":
                a, b = ("‘", "’") if c[0]["t"] == "SingleQuote" else ("“", "”")
                out.append(a + self.inline(c[1]) + b)
            elif t in ("Span", "SmallCaps", "Underline"):
                out.append(self.inline(c[1] if t == "Span" else c))
            elif t == "Note":
                self.notes.append((len(self.notes) + 1, self.inline([y for b in c for y in b["c"]]).strip()))
                out.append(f"<sup>{len(self.notes)}</sup>")
            elif t == "Link" and c[2][0].startswith("z:"):
                out.append(self.marker(self.scan.marks[int(c[2][0][2:])]))
            elif t == "Link":
                out.append(f'<a href="{html.escape(c[2][0])}" target="_blank" rel="noopener">{self.inline(c[1])}</a>')
            elif t == "Code":
                out.append(f"<code>{html.escape(c[1])}</code>")
            elif t == "RawInline":
                if c[1].strip() not in ("{}", ""):
                    self.wrong(f"this command is not known here: {c[1][:80]}")
            else:
                self.wrong(f"pandoc's {t} is not known here")
        return re.sub(r" {2,}", " ", "".join(out))

    def marker(self, m):
        k = m[0]
        if k in ("line", "more", "list", "name", "table"):
            return ""
        if k == "skip":
            self.count["eq"] += m[1]
            return ""
        if k == "label":
            self.label(m[1])
            return f'<span data-label="{html.escape(m[1])}"></span>' if self.item else ""
        if k in ("math", "picture"):
            self.at = m[2] if k == "picture" else m[3]
            numbered, labels = m[-2:] if k == "math" else m[4:6]
            n = None
            if numbered:
                self.count["eq"] += numbered is True
                n = str(self.count["eq"]) if numbered is True else numbered
                for lab in labels:
                    self.labels[lab] = (n, self.cur["id"] if self.cur else None, "equation")
            self.maths.append({"tex": m[1] if k == "math" else m[6], "display": k == "picture" or m[2], "n": n, "picture": m[1] if k == "picture" else None, "line": self.at})
            return f"\x01{len(self.maths) - 1}\x01"
        if k in ("ref", "eqref"):
            return f"\x02{m[1]}|{k}|{m[2]}\x02"
        if k == "cite":
            links = []
            for key in m[1]:
                if key not in self.cites:
                    self.wrong(f"no work has the key {key}", m[2])
                links.append(f'<a class="ref" href="#/ref-{self.cites.get(key)}">{self.cites.get(key)}</a>')
            return f'<span class="cites">[{", ".join(links)}'
        if k == "close":
            return m[1]
        if k == "step":
            self.steps += 1
            return f'<strong class="step">Step {self.steps}. '
        if k == "panel":
            return f"({m[1]}) "
        if k == "qed":
            return '<span class="qed">∎</span>'
        self.wrong(f"\\{k} stands inside a list or a formula: put it before", *m[2:3])
        return ""


# ---- References and formulas ----

def link(walk, other=None):
    """Turns the marks of references into links, in every passage. `other` has the labels of the sections that are not built now."""
    o = "" if walk.own else "o"

    def place(lab):
        n, pid, kind, *sec = walk.labels[lab]
        if kind == "section":
            pid = next((p["id"] for s in walk.sections[sec[0]:] for p in s["passages"]), None)
        return n, pid

    def refer(m):
        lead, lab, kind, line = m[1] or "", m[2], m[3], int(m[4])
        if lab in walk.labels:
            n, pid = place(lab)
        elif other and lab in other:
            n, pid = other[lab]
        elif not walk.own:
            # The printed paper has two question marks here.
            print(f"notice: main.tex:{line} refers to {lab}, which does not exist, and the paper prints ??")
            return f"{lead}??"
        else:
            walk.wrong(f"no place has the label {lab}", line)
            return m[0]
        n = f"({n})" if kind == "eqref" else n
        return f'<a class="ref" href="#/{pid}">{lead.strip() + chr(160) if lead.strip() and lead != lead.strip() else lead}{n}</a>'
    # The edition also names sections and statements in plain words, "Sections 8.1 and 8.2". Those that it has become links as well.
    known = {}
    for k, s in enumerate(walk.sections):
        if first := next((p["id"] for x in walk.sections[k:] for p in x["passages"]), None):
            known["Section", s.get("number")] = first
        known.update({(p["what"], p["n"]): p["id"] for p in s["passages"] if p["kind"] == "statement"})

    def named(m):
        if re.match(r"\(|\s+(?:of|in)\s+(?:\Z|\[|the paper)", m.string[m.end():]):
            return m[0]
        kind = m[1]
        link_ = lambda n: f'<a class="ref" href="#/{known[kind, n[2]]}">{(n[1] or "").replace(" ", chr(160))}{n[2]}</a>' if (kind, n[2]) in known else n[0]
        return re.sub(rf"({kind}s?[ \u00a0])?(\d+(?:\.\d+)*[a-z]?)", link_, m[0])

    def plainly(h):
        out, inside = [], 0
        for part in re.split(r"(<[^>]*>)", h):
            if part.startswith("<"):
                # A link, or a citation, whose brackets may name a section of another work.
                if part.startswith("</"):
                    inside -= inside > 0
                elif inside or part.startswith("<a ") or 'class="cites"' in part:
                    inside += part != "<br>"
            elif not inside:
                part = re.sub(rf"\b(Section|{'|'.join(k.capitalize() for k in KINDS)})s?[ \u00a0]\d+(?:\.\d+)*[a-z]?\b(?:(?:, | and |, and )\d+\.\d+(?:\.\d+)*[a-z]?\b)*", named, part)
            out.append(part)
        return "".join(out)
    fix = lambda h: re.sub(rf"((?<![\w.]){NAMED}[ \u00a0]*)?\x02([^|\x02]*)\|(\w+)\|(\d+)\x02", refer, h)
    for s in walk.sections:
        s["title"] = fix(s["title"])
        for p in s["passages"]:
            # A reference to a formula of the same passage is no link, because it would lead nowhere.
            p["html"] = re.sub(rf'<a class="ref" href="#/{re.escape(p["id"])}">(.*?)</a>', r"\1", fix(p["html"]))
            if walk.own and other is None and s["id"] != "ref":
                p["html"] = plainly(p["html"])
            if "name" in p:
                p["name"] = fix(p["name"])
            if p.get("proves") and p["proves"] not in walk.labels and not (other and p["proves"] in other):
                walk.wrong(f"a proof names {p['proves']}, which no statement has", p["lines"][0])
    return o


def pictures(sources, preamble):
    """Compiles the diagrams and the authors' TikZ to SVG with one run of tectonic: [(svg, width, height in em)]. Black becomes currentColor.
    A drawing that has been made before is taken from the folder of temporary files, for a run of tectonic can take a minute."""
    defs = "\n".join(l for l in preamble.splitlines() if re.match(r"\\(def|newcommand|DeclareMathOperator)", l))
    kept = Path(tempfile.gettempdir()) / "coulomb-reader-drawings"
    kept.mkdir(exist_ok=True)
    sources = list(sources)
    own = {t: shown(m[1]) for t in sources if (m := re.fullmatch(r"\\shown\{([\w-]+)\}", t))}
    if own:
        rest = [t for t in sources if t not in own]
        made = iter(pictures(rest, preamble) if rest else [])
        return [own[t] if t in own else next(made) for t in sources]
    names = [hashlib.sha256(f"2\n{defs}\n{t}".encode()).hexdigest()[:12] for t in sources]
    new = {n: t for n, t in zip(names, sources) if not (kept / f"{n}.json").exists()}
    if new:
        compiled(new, defs, kept)
    return [tuple(json.loads((kept / f"{n}.json").read_text())) for n in names]


def shown(name):
    """A drawing of edition/figures, in the size in which the PDF sets it. Its marks keep the classes of their roles."""
    s = (EDITION / f"figures/{name}.svg").read_text()
    w, h = map(float, re.search(r'viewBox="0 0 ([\d.]+) ([\d.]+)"', s).groups())
    s = s.replace(' xmlns:xlink="http://www.w3.org/1999/xlink"', "").replace("xlink:href", "href")
    s = re.sub(r'(id="|href="#|url\(#)', rf"\g<1>{name}-", s)
    alt = json.loads((EDITION / f"figures/{name}.json").read_text())["alt"]
    return re.sub(r">\s+<", "><", s).strip().replace("<svg", f'<svg data-alt="{html.escape(alt)}"', 1), 0.88 * w / 10, 0.88 * h / 10


def compiled(sources, defs, kept):
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        doc = "\\documentclass[multi=page,border=1.2pt]{standalone}\n\\usepackage{amssymb,amsmath,mathtools,tikz-cd,tikz}\n\\usetikzlibrary{shapes.geometric,calc}\n" + defs + "\n\\begin{document}\n" + "\n".join(f"\\begin{{page}}{t}\\end{{page}}" for t in sources.values()) + "\n\\end{document}\n"
        (tmp / "d.tex").write_text(doc)
        done = subprocess.run(["tectonic", "--chatter", "minimal", str(tmp / "d.tex")], capture_output=True, text=True)
        if not (tmp / "d.pdf").exists():
            at = re.search(r"d\.tex:(\d+): (.*)", done.stderr)
            upto = "\n".join(doc.split("\n")[:int(at[1])]) if at else ""
            which = list(sources.values())[max(0, upto.count("\\begin{page}") - 1)]
            sys.exit(f"tectonic does not set the diagrams: {at[2]}\nin the one that begins {' '.join(which.split())[:160]}" if at else f"tectonic does not set the diagrams: {done.stderr[-900:]}")
        for k, name in enumerate(sources):
            subprocess.run(["pdftocairo", "-svg", "-f", str(k + 1), "-l", str(k + 1), str(tmp / "d.pdf"), str(tmp / "o.svg")], check=True)
            s = re.sub(r"<\?xml[^>]*\?>\s*", "", (tmp / "o.svg").read_text())
            w, h = map(float, re.search(r'viewBox="0 0 ([\d.]+) ([\d.]+)"', s).groups())
            s = re.sub(r'(<svg\b[^>]*?) width="[^"]*" height="[^"]*"', r"\1", s, count=1)
            s = s.replace(' xmlns:xlink="http://www.w3.org/1999/xlink"', "").replace("xlink:href", "href").replace(' version="1.1"', "")
            s = re.sub(r"rgb\(0%, 0%, 0%\)", "currentColor", s)
            s = re.sub(r"rgb\(100%, 0%, 0%\)", "var(--paper-red, #d00000)", s)
            s = re.sub(r"rgb\(0%, 0%, 100%\)", "var(--paper-blue, #0000e0)", s)
            s = re.sub(r'(id="|href="#|url\(#)', rf"\g<1>d{name[:6]}-", s)
            s = re.sub(r' (?:fill|stroke)-opacity="1"| stroke-miterlimit="10"', "", s)
            part = kept / f"{name}.{os.getpid()}"
            part.write_text(json.dumps([re.sub(r">\s+<", "><", s).strip(), w / 10, h / 10]))
            part.rename(kept / f"{name}.json")


def typeset(walk, macros, drawn, how="set"):
    """Puts the formulas and diagrams into the passages. Punctuation that touches a short formula stays on its line."""
    todo = [m for m in walk.maths if m["picture"] is None]
    done = subprocess.run(["node", str(ROOT / "tools/math.mjs"), how], input=json.dumps({"macros": macros, "items": [{"tex": m["tex"], "display": m["display"]} for m in todo]}), capture_output=True, text=True)
    if done.returncode:
        sys.exit(f"tools/math.mjs: {done.stderr[-900:]}")
    for m, r in zip(todo, json.loads(done.stdout)):
        m.update(r)
        if "error" in r:
            walk.wrong(f"KaTeX refuses {m['tex'][:80]!r}: {r['error']}", m["line"])
    if how == "try":
        return
    stop()

    def put(m):
        x = walk.maths[int(m[2])]
        pre, post = m[1] or "", m[3] or ""
        if x["picture"] is not None:
            svg, w, h = drawn[x["picture"]]
            alt = re.search(r'^<svg data-alt="([^"]*)"', svg)
            body = svg.replace(alt[0], "<svg", 1) if alt else svg
            body = body.replace("<svg", f'<svg class="cd" role="img" aria-label="{alt[1] if alt else "Diagram"}" style="width:{w:.2f}em;height:{h:.2f}em"', 1)
            body, b = f'<span class="katex" data-tex="{html.escape(x["tex"])}">{body}</span>', w
        else:
            body, w, b = x["html"], x["w"], x["b"]
        if x["display"]:
            number = f'<span class="eq-n">({x["n"]})</span>' if x["n"] else ""
            return f'{pre}<span class="eq{" eq--n" if number else ""}"><span class="eq-m" style="--w:{w:g};--b:{b:g}">{body}</span>{number}</span>{post}'
        if b > 15:
            body = body.replace('<span class="katex"', f'<span class="katex wide" style="--b:{b:g}"', 1)
        return f'<span class="nb">{pre}{body}{post}</span>' if pre or post else body

    fix = lambda h: re.sub(r"([(\[‘“]*)\x01(\d+)\x01((?:[,.;:!?)\]’”]|-\w+)*)", put, h)
    for s in walk.sections:
        s["title"] = fix(s["title"])
        for p in s["passages"]:
            p["html"] = fix(p["html"])
            if "name" in p:
                p["name"] = fix(p["name"])
            if bad := re.search(r"[\x01\x02]|\\href", p["html"]):
                walk.wrong(f"a marker is left in {p['id']}: {p['html'][max(0, bad.start() - 60):bad.end() + 60]!r}", p["lines"][0])


# ---- The works ----

def works(extra=()):
    """The authors' 44 works in the order of main.bbl, then those that the edition adds: [(key, TeX)]."""
    bbl = (PAPER / "main.bbl").read_text()
    out = [(m[1], m[2].strip()) for m in re.finditer(r"\\bibitem\{([^}]*)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", bbl, re.S)]
    for w in extra:
        if missing := [k for k in ("key", "authors", "title", "year", "address") if not w.get(k)]:
            errors.append(f"edition/edition.bib.json: {w.get('key', w)} has no {', '.join(missing)}")
            continue
        authors = w["authors"] if isinstance(w["authors"], str) else ", ".join(w["authors"][:-1]) + " and " * (len(w["authors"]) > 1) + w["authors"][-1]
        out.append((w["key"], f"{authors}.\n\\newblock {w['title']}.\n\\newblock {w['place'] + ', ' if w.get('place') else ''}{w['year']}.\n\\newblock \\url{{{w['address']}}}."))
    return out


def set_works(list_, version):
    """The references as a section of the text."""
    class Bib(Scan):
        def __init__(self):
            super().__init__([], lambda n: "main.bbl")
            text = ["\\section*{References}"]
            for k, (key, tex) in enumerate(list_, 1):
                tex = re.sub(r"\\newblock\s*", "", tex)
                tex = re.sub(r"(arXiv:)(\d{4}\.\d{4,5}|math/\d{7})", r"\\href{https://arxiv.org/abs/\2}{\1\2}", tex)
                tex = re.sub(r"(?<=page )(math/\d{7})", r"\\href{https://arxiv.org/abs/\1}{\1}", tex)
                tex = re.sub(r"\$([^$]*)\$", lambda m: self.mark("math", m[1], False, 0, 0, False, []), tex)
                text.append(f"\\begin{{center}}{self.mark('work', key, k)}\n\n{tex}\n\n\\end{{center}}")
            self.out = "\n\n".join(text)
    return Walk(Bib(), version, cites={})


def merge(walk, refs):
    """Adds the section of the references to the text."""
    shift = len(walk.maths)
    walk.maths += refs.maths
    for s in refs.sections:
        for p in s["passages"]:
            p["html"] = re.sub(r"\x01(\d+)\x01", lambda m: f"\x01{int(m[1]) + shift}\x01", p["html"])
            del p["lines"]
        walk.sections.append(s)


# ---- The two texts ----

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n")


def order(p):
    """A passage with its fields in the order of types.ts."""
    return {k: p[k] for k in ("id", "kind", "what", "n", "name", "proves", "label", "html", "drawings", "page", "lines") if p.get(k) not in (None, "")}


def total(sections):
    ps = [p for s in sections for p in s["passages"]]
    k = lambda x: sum(p["kind"] == x for p in ps)
    return f"{len(ps)} passages: {k('text')} paragraphs, {k('statement')} statements, {k('proof')} paragraphs of proofs, {k('figure')} figures, {k('ref')} works"


def read_original():
    raw = (PAPER / "main.tex").read_text().split("\n")
    at = next(i for i, l in enumerate(raw) if l.startswith(r"\begin{document}"))
    scan = Scan([(i + 1, l) for i, l in enumerate(raw) if i > at and not l.startswith(r"\end{document}")], lambda n: f"main.tex:{n}")
    list_ = works()
    return scan, "\n".join(raw[:at]), list_


def original():
    scan, preamble, list_ = read_original()
    walk = Walk(scan, "original", cites={k: n for n, (k, _) in enumerate(list_, 1)})
    merge(walk, set_works(list_, "original"))
    link(walk)
    numbers(walk)
    stop()
    out = FIGURES / "original"
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    drawn = dict(zip((k for k, (_, s) in enumerate(scan.drawings) if isinstance(s, str)), pictures([s for _, s in scan.drawings if isinstance(s, str)], preamble)))
    for k, (name, s) in enumerate(scan.drawings):
        if isinstance(s, Path):
            shutil.copyfile(s, FIGURES / name)
        elif name:
            svg, w, h = drawn[k]
            (FIGURES / f"{name}.svg").write_text(svg.replace("<svg", f'<svg width="{w * 16:.0f}" height="{h * 16:.0f}"', 1) + "\n")
    typeset(walk, macros_of(preamble), drawn)
    stop()
    pages(walk.sections, ROOT / "paper/original.pdf")
    title = re.sub(r"\s+", " ", group(preamble, re.search(r"^\\title(?=\{)", preamble, re.M).end())[0])
    names = re.sub(r"\$\{\}\^\{[^}]*\}\$", "", group(preamble, re.search(r"^\\author(?=\{)", preamble, re.M).end())[0]).split(", ")
    write(DATA / "original.json", {"version": "original", "title": title, "authors": names, "date": "6 June 2024", "sections": [{**s, "passages": [order(p) for p in s["passages"]]} for s in walk.sections]})
    print(f"original.json: {total(walk.sections)}; {len(walk.maths)} formulas, {sum(m['n'] is not None for m in walk.maths)} numbered; {len(scan.drawings)} drawings and diagrams")


def edition_source(only=None):
    """The TeX of the edition as one list of lines, and the file and line of each."""
    rows, files = [], []
    for n in ([only] if only is not None else range(9)):
        f = EDITION / f"sections/{n}.tex"
        if not f.exists():
            errors.append(f"edition/sections/{n}.tex is missing")
            continue
        for k, l in enumerate(f.read_text().split("\n"), 1):
            files.append(f"edition/sections/{n}.tex:{k}")
            rows.append((len(files), l))
        rows.append((len(files), ""))
    return rows, lambda k: files[max(0, k - 1)] if files else "edition"


def extra_works():
    f = EDITION / "edition.bib.json"
    return json.loads(f.read_text()) if f.exists() else []


def load_changes(only=None):
    out = {}
    for n in ([only] if only is not None else range(9)):
        f = EDITION / f"changes/{n}.json"
        if not f.exists():
            errors.append(f"edition/changes/{n}.json is missing")
            continue
        try:
            here = json.loads(f.read_text())
        except json.JSONDecodeError as e:
            errors.append(f"edition/changes/{n}.json: {e}")
            continue
        for k, v in here.items():
            k = own_id(k)
            if k in out:
                errors.append(f"edition/changes/{n}.json: {k} has two entries")
            out[k] = {**v, "file": f"edition/changes/{n}.json"}
    return out


def funnel(only=None):
    before = json.loads((DATA / "original.json").read_text())
    theirs = {p["label"]: p for s in before["sections"] for p in s["passages"] if p["kind"] == "statement" and p.get("label")}
    old = {p["id"] for s in before["sections"] for p in s["passages"]}
    rows, where = edition_source(only)
    stop()  # Where a section is missing, its labels would be missing too.
    scan = Scan(rows, where)
    list_ = works(extra_works())
    keys = {k: n for n, (k, _) in enumerate(list_, 1)}
    walk = Walk(scan, "funnel", first=max(0, only - 1) if only else 0, cites=keys)
    if only is None:
        merge(walk, set_works(list_, "funnel"))
    # The numbers of the statements are those of the paper.
    for s in walk.sections:
        for p in s["passages"]:
            t = theirs.get(p.get("label")) if p["kind"] == "statement" else None
            if t and (t["n"], t["what"]) != (p["n"], p["what"]):
                walk.wrong(f"{p['label']} is {p['what']} {p['n']} here and {t['what']} {t['n']} in the paper", p["lines"][0])
    if only is None and not any(e.endswith("is missing") for e in errors):
        have = {p.get("label") for s in walk.sections for p in s["passages"]}
        errors.extend(f"edition: {t['what']} {t['n']} of the paper ({k}) is not in the edition" for k, t in theirs.items() if k not in have)
        # Those to which the authors gave no label are found by their numbers.
        kinds = {p["n"]: p["what"] for s in walk.sections for p in s["passages"] if p["kind"] == "statement"}
        errors.extend(f"edition: {p['what']} {p['n']} of the paper, which has no label, is {kinds.get(p['n'], 'not')} in the edition" for s in before["sections"] for p in s["passages"] if p["kind"] == "statement" and not p.get("label") and kinds.get(p["n"]) != p["what"])
    o_scan, _, o_list = read_original()
    o_walk = Walk(o_scan, "original", cites={k: n for n, (k, _) in enumerate(o_list, 1)})
    # One section alone may refer to a place of the paper, or to a label in another section of the edition.
    others = {k: ("?", None) for f in sorted(EDITION.glob("sections/**/*.tex")) for k in re.findall(r"\\label\{([^}]*)\}", f.read_text())} if only is not None else {}
    others.update((k, (v[0], v[1])) for k, v in o_walk.labels.items())
    link(walk, others if only is not None else None)
    for k, v in walk.labels.items():
        w = o_walk.labels.get(k)
        if only is None and w and w[2] == v[2] and v[2] in ("equation", "figure") and w[0] != v[0]:
            print(f"notice: {v[2]} {k} is number {v[0]} here and {w[0]} in the paper")
    # Every passage says how it came from the paper.
    changes = load_changes(only)
    mine = [p for s in walk.sections if s["id"] != "ref" for p in s["passages"]]
    for p in mine:
        if p["id"] not in changes:
            walk.wrong(f"{p['id']} has no entry in edition/changes", p["lines"][0])
    ids = {p["id"] for p in mine}
    for k, v in changes.items():
        if k not in ids:
            errors.append(f"{v['file']}: {k} is no passage of the edition")
        for f in v.get("from", []):
            if f not in old:
                errors.append(f"{v['file']}: {k} comes from {f}, which is no passage of the paper")
        if not v.get("kinds") or (bad := [x for x in v["kinds"] if x not in CHANGE]):
            errors.append(f"{v['file']}: {k} has the kinds {v.get('kinds')}, and each must be one of {', '.join(CHANGE)}")
        elif not v.get("why") and v["kinds"] != ["same"]:
            errors.append(f"{v['file']}: {k} does not say why")
    for p in mine:
        for d in p.get("drawings", []):
            if not (EDITION / f"figures/{d['name']}.svg").exists():
                walk.wrong(f"edition/figures/{d['name']}.svg does not exist", p["lines"][0])
    whys = reasons(changes, walk, others, keys)
    preamble = (EDITION / "edition.sty").read_text().partition("% ---- The authors' macros")[2]
    macros = macros_of(preamble)
    if errors or only is not None:
        # The formulas are looked at as well, so that one run finds every mistake. One section alone is not measured.
        typeset(walk, macros, {}, "try")
        typeset(whys, macros, {}, "try")
        stop()
    drawn = dict(enumerate(pictures([s for _, s in scan.drawings], preamble)))
    stop()
    if only is not None:
        print(f"section {only} is in order. {total(walk.sections)}; {len(walk.maths)} formulas")
        return
    typeset(walk, macros, drawn)
    typeset(whys, macros, {})
    stop()
    for p in mine:
        for d in p.get("drawings", []):
            shutil.copyfile(EDITION / f"figures/{d['name']}.svg", FIGURES / f"{d['name']}.svg")
    pdf = WEB / "public/funnel.pdf"
    if pdf.exists():
        pages(walk.sections, pdf)
    else:
        print("web/public/funnel.pdf does not exist yet, so the passages have no pages: run tools/pdf.sh, then this again")
    for p in mine:
        p.pop("lines", None)
    head = (EDITION / "sections/0.tex").read_text()
    title = re.search(r"\\title(?=\{)", head)
    title = re.sub(r"\s+", " ", group(head, title.end())[0]) if title else before["title"]
    write(DATA / "funnel.json", {"version": "funnel", "title": title, "authors": before["authors"], "date": before["date"], "sections": [{**s, "passages": [order(p) for p in s["passages"]]} for s in walk.sections]})
    said = {p["id"]: p["html"] for s in whys.sections for p in s["passages"]}
    write(WEB / "content/changes.json", {p["id"]: {"from": changes[p["id"]].get("from", []), "kinds": changes[p["id"]]["kinds"], "why": said.get(p["id"], ""), **({"full": full} if (full := changes[p["id"]].get("full")) else {})} for p in mine})
    print(f"funnel.json: {total(walk.sections)}; {len(walk.maths)} formulas\nchanges.json: {len(mine)} entries")


def reasons(changes, walk, other, keys):
    """The reasons of the changes as HTML. They may use formulas, references and citations."""
    rows, ks = [], [k for k, v in changes.items() if v.get("why")]
    for k in ks:
        rows += [(len(rows) + 1, changes[k]["why"].replace("\n", " ")), (len(rows) + 2, "")]
    scan = Scan(rows, lambda n: f"{changes[ks[(n - 1) // 2]]['file']}, {ks[(n - 1) // 2]}" if ks and n else "edition/changes")
    done = Reasons(scan, keys, ks)
    link(done, {**other, **{l: (v[0], v[1] or next((p["id"] for s in walk.sections[v[3]:] for p in s["passages"]), None) if v[2] == "section" else v[1]) for l, v in walk.labels.items()}})
    return done


class Reasons(Walk):
    """The reasons, each one paragraph, held as the passages of one section."""

    def __init__(self, scan, keys, ks):
        self.ks = ks
        super().__init__(scan, "funnel", cites=keys)

    def text(self, inlines):
        if not self.sections:
            self.sections.append({"id": "why", "title": "", "level": 2, "passages": []})
        n = min(self.lines_in(inlines), default=1)
        self.at = n
        self.sections[0]["passages"].append({"id": self.ks[(n - 1) // 2], "kind": "text", "html": self.inline(inlines).strip(), "lines": [n, n]})


# ---- Against the PDF ----

def dests(pdf):
    """The named places of a PDF and their pages."""
    out = subprocess.run(["pdfinfo", "-dests", str(pdf)], capture_output=True, text=True, check=True).stdout
    return {m[2]: int(m[1]) for m in re.finditer(r'^\s*(\d+) \[.*?\] "(.*)"$', out, re.M)}


def numbers(walk):
    """The numbers of sections, statements, formulas and figures are those of the printed paper: the names that hyperref gave to its places."""
    d = dests(ROOT / "paper/original.pdf")
    has = lambda kind: {k.removeprefix(kind + ".") for k in d if re.fullmatch(re.escape(kind) + r"\.[\d.]+", k)}
    ps = [p for s in walk.sections for p in s["passages"]]
    mine = {"theorem": {p["n"] for p in ps if p["kind"] == "statement"}, "figure.caption": None, "equation": {f"{n}" for n in range(1, walk.count["eq"] + 1)}}
    toc = {(m[1], m[2]) for m in re.finditer(r"\\contentsline \{(?:sub)*section\}\{\\numberline \{([\d.]+)\}.*?\}\{(\d+)\}\{(?:sub)*section\.[\d.]+\}", (PAPER / "main.toc").read_text())}
    ours = {s["number"] for s in walk.sections if "number" in s}
    pairs = [("sections", ours, {n for n, _ in toc}), ("statements", mine["theorem"], has("theorem")), ("numbered formulas", len(mine["equation"]), len(has("equation"))), ("figures", walk.count["fig"], len(has("figure.caption")))]
    for name, a, b in pairs:
        if a != b:
            errors.append(f"{name}: {sorted(a ^ b) if isinstance(a, set) else (a, b)} differ from the printed paper")


FOLD = str.maketrans({"−": "-", "–": "-", "—": "-", "’": "'", "‘": "'", "“": '"', "”": '"', "\u00a0": " ", "ﬃ": "ffi", "ﬄ": "ffl", "ﬀ": "ff", "ﬁ": "fi", "ﬂ": "fl"})
WORD = re.compile(r"[A-Za-z]{2,}|\d+")
bare = lambda s: re.sub(r"[\u0300-\u036f]", "", unicodedata.normalize("NFKD", s.translate(FOLD)))


def pdf_words(pdf):
    """The words and numbers of every page. A word broken at the end of a line is one word."""
    text = subprocess.run(["pdftotext", str(pdf), "-"], capture_output=True, text=True, check=True).stdout
    text = re.sub(r"([a-z])-\n([a-z])", r"\1\2", bare(text))
    return [WORD.findall(p) for p in text.removesuffix("\f").split("\f")]


def prose(h):
    """The words of a passage outside its formulas, and those that its formulas show."""
    out, inside = [], []
    h = re.sub(r"<math\b.*?</math>", "", h, flags=re.S)
    depth = 0
    for tag, text in re.findall(r"(<[^>]*>)|([^<]+)", h):
        if tag.startswith("</"):
            depth -= depth > 0
            out.append(" " if re.match(r"</(p|li|div|td|th|span)", tag) and not depth else "")
        elif tag:
            if depth or 'class="katex' in tag:
                depth += not tag.endswith("/>")
                out.append(" ")
            elif re.match(r"<(p|li|div|td|th|br)", tag):
                out.append(" ")
        else:
            (inside if depth else out).append(text)
    fold = lambda x: WORD.findall(bare(html.unescape("".join(x))))
    return fold(out), fold([" ".join(inside)])


def pages(sections, pdf):
    """Gives every passage its page: from the places that the PDF names, or else from its first words."""
    d, text = dests(pdf), pdf_words(pdf)
    raw = subprocess.run(["pdftotext", str(pdf), "-"], capture_output=True, text=True, check=True).stdout.split("\f")
    ps = [p for s in sections for p in s["passages"]]
    captions = {n: k for k, t in enumerate(text, 1) for a, n in zip(t, t[1:]) if a == "Figure" and re.search(rf"^Figure {n}[:.]", raw[k - 1], re.M)}
    for p in ps:
        if p["kind"] == "figure":
            p["page"] = d.get(f"psg.{p['id']}") or captions.get(p["n"])
            continue
        known = {"statement": f"theorem.{p.get('n')}", "ref": f"cite.{p.get('label')}"}.get(p["kind"], "")
        p["page"] = d.get(f"psg.{p['id'].replace('abstract-', '0-')}") or d.get(known)
    before = 1
    for s in sections:
        head = d.get(("sub" * (s["level"] - 2)) + f"section.{s.get('number')}")
        before = max(before, head or 1)
        for k, p in enumerate(s["passages"]):
            if not p["page"]:
                limit = next((q["page"] for q in ps[ps.index(p) + 1:] if q["page"] and q["kind"] == "statement"), len(text))
                mine = prose(p["html"])[0]
                runs = {tuple(mine[i:i + 3]) for i in range(min(22, len(mine) - 2))}
                score = {n: len(runs & {tuple(text[n - 1][i:i + 3]) for i in range(len(text[n - 1]) - 2)}) for n in range(before, max(limit, before) + 1)}
                p["page"] = max(score, key=lambda n: (score[n], -n)) if any(score.values()) else before
            if p["kind"] != "figure":
                before = max(before, p["page"])


def compare(version, pdf):
    from collections import Counter
    from difflib import SequenceMatcher
    paper, text = json.loads((DATA / f"{version}.json").read_text()), pdf_words(pdf)
    # The list of changes at the end is made from edition/changes and is no part of the text.
    text = text[:min((n for k, n in dests(pdf).items() if k.startswith("chg.")), default=len(text) + 1) - 1]
    used = [[False] * len(t) for t in text]
    missing, moved, count, letters = [], 0, 0, Counter()
    for s in paper["sections"]:
        heading = prose(s["title"])[0]
        for k, p in enumerate(s["passages"]):
            head = [*(heading if k == 0 else []), *(WORD.findall(f"{p.get('what', '')} {p.get('n', '')} ") if p["kind"] != "ref" else []), *prose(p.get("name", ""))[0]]
            mine, inside = prose(p["html"])
            letters.update(w for w in prose(s["title"])[1] * (k == 0) + inside)
            mine = head + mine
            count += len(mine)
            places = [(n, i) for n in range(p["page"] - 1, min(len(text), p["page"] + 2)) for i in range(len(text[n])) if not used[n][i]]
            theirs = [text[n][i] for n, i in places]
            found = [False] * len(mine)
            for a, b, size in SequenceMatcher(None, mine, theirs, autojunk=False).get_matching_blocks():
                for x in range(size):
                    found[a + x] = True
                    n, i = places[b + x]
                    used[n][i] = True
            for i, w in enumerate(mine):
                if not found[i]:
                    missing.append((p["id"], p["page"], w))
    for pid, page, w in missing[:]:
        spot = next(((n, j) for n in sorted(range(max(0, page - 4), min(len(text), page + 3)), key=lambda n: abs(n - page + 1)) for j, x in enumerate(text[n]) if x == w and not used[n][j]), None)
        if spot:
            used[spot[0]][spot[1]] = True
            moved += 1
            missing.remove((pid, page, w))
    # pdftotext runs a word together with a formula or a word beside it.
    glued = 0
    for pid, page, w in missing[:]:
        spot = next(((n, j) for n in range(max(0, page - 2), min(len(text), page + 1)) for j, x in enumerate(text[n]) if w in x and x != w and not used[n][j]), None)
        if spot:
            glued += 1
            missing.remove((pid, page, w))
    # A word that is broken at the end of a line, with the text of a margin or of a figure between its two parts.
    broken = 0
    for pid, page, w in missing[:]:
        free = {}
        for n in range(max(0, page - 2), min(len(text), page + 2)):
            for j, x in enumerate(text[n]):
                if not used[n][j]:
                    free.setdefault(x, (n, j))
        # Each part may be run together with the word beside it.
        part = lambda a: free.get(a) or len(a) > 3 and next((at for x, at in free.items() if x.startswith(a) or x.endswith(a)), None)
        cut = next((k for k in range(2, len(w) - 1) if part(w[:k]) and part(w[k:])), None)
        if cut:
            broken += 1
            missing.remove((pid, page, w))
            for n, j in {part(w[:cut]), part(w[cut:])}:
                used[n][j] = text[n][j] in (w[:cut], w[cut:])
    # A common word can be matched with its copy in the next passage, so that the last passage of a page finds none. Then the whole PDF has it as
    # often as the whole text.
    said = Counter(w for s in paper["sections"] for h in (s["title"], *(x for p in s["passages"] for x in (p["html"], p.get("name", "")))) for w in prose(h)[0])
    shown = Counter(w for t in text for w in t)
    enough = lambda w: shown[w] + sum(c for x, c in shown.items() if x != w and len(w) > 2 and (x.startswith(w) or x.endswith(w)) and x not in said) >= said[w]
    counted = [m for m in missing if enough(m[2])]
    missing = [m for m in missing if m not in counted]
    print(f"{version}: {count} words and numbers outside the formulas, {moved} of them elsewhere on their page or beside it, {glued} run together with a neighbour, {broken} broken over two lines, {len(counted)} known only by their number in the whole PDF, {len(missing)} not in the PDF")
    by = {}
    for pid, _, w in missing:
        by.setdefault(pid, []).append(w)
    for pid, ws in by.items():
        print(f"   {pid}: {' '.join(ws)}")
    # What the PDF has besides: the words of the formulas, and what the reader does not repeat.
    left = Counter(w for n, t in enumerate(text) for i, w in enumerate(t) if not used[n][i])
    joined = " ".join(w for w in left.elements())
    lost = {w: c - joined.count(w) for w, c in letters.items() if c > joined.count(w)}
    print(f"   {sum(letters.values())} words and numbers inside the formulas; fewer in the PDF: {', '.join(f'{w} ({c})' for w, c in sorted(lost.items())) or 'none'}")
    rest = {}
    for n, t in enumerate(text, 1):
        for i, w in enumerate(t):
            if not used[n - 1][i] and len(w) > 3 and w.isalpha() and not any(w in m or m in w for m in letters if len(m) > 2):
                rest.setdefault(w, []).append(n)
    print("   only in the PDF (page): " + ", ".join(f"{w} ({ns[0]}{f' and {len(ns) - 1} more' if len(ns) > 1 else ''})" for w, ns in rest.items() if ns[0] > 2))
    print(f"   and on pages 1 and 2, with the list of contents: {sum(n <= 2 for ns in rest.values() for n in ns)} words")


def check():
    compare("original", ROOT / "paper/original.pdf")
    if (DATA / "funnel.json").exists() and (WEB / "public/funnel.pdf").exists():
        compare("funnel", WEB / "public/funnel.pdf")
    else:
        print("funnel: no text or no PDF yet")


def listing(version):
    for s in json.loads((DATA / f"{version}.json").read_text())["sections"]:
        print(f"== {s.get('number', '')} {' '.join(prose(s['title'])[0])}")
        for p in s["passages"]:
            print(f"{p['id']} [{p['kind']}{' ' + p.get('what', '') + ' ' + p.get('n', '') if p.get('n') else ''}] p{p.get('page')} {p.get('lines', '')} {len(prose(p['html'])[0])}w {' '.join(prose(p['html'])[0])[:110]}")


def tex(folder, only=None):
    """references.tex and changes.tex for the PDF of the edition, or of one of its sections."""
    folder, list_ = Path(folder), works(extra_works())
    (folder / "references.tex").write_text("\\begin{thebibliography}{99}\n" + "\n\n".join(f"\\bibitem{{{k}}}\n{t}" for k, t in list_) + "\n\\end{thebibliography}\n")
    old = {p["id"]: p for s in json.loads((DATA / "original.json").read_text())["sections"] for p in s["passages"]}
    changes, marks, rows, head = load_changes(only and int(only)), [], [], None
    place = lambda f: f"{old[f]['what']} {old[f]['n']}" if old[f].get("n") else f"p. {old[f]['page']}"
    for k, v in changes.items():
        if v.get("kinds") == ["same"]:
            continue
        k = k.replace("abstract-", "0-")
        marks.append(f"\\changed{{{k}}}")
        sec = k.split("-")[0]
        if sec != head:
            head = sec
            rows.append(f"\\changehead{{{'Title page' if sec == '0' else 'Section ' + sec}}}")
        places = list(dict.fromkeys(place(f) for f in v.get("from", []) if f in old))
        rows.append(f"\\change{{{k}}}{{{', '.join(v.get('kinds', []))}}}{{{', '.join(places)}}}{{{v.get('why', '')}}}")
    errors.clear()
    # The funnel edition has its list of changes on the website only.
    (folder / "changes.tex").write_text("\n".join(marks) + "\n" + ("" if os.environ.get("EDITION") == "short" else "\\gdef\\changerows{%\n" + "\n".join(rows) + "}\n"))


if __name__ == "__main__":
    todo = {"original": original, "funnel": lambda n=None: funnel(int(n) if n else None), "check": check, "list": listing, "tex": tex}
    if len(sys.argv) < 2 or sys.argv[1] not in todo:
        sys.exit(__doc__)
    todo[sys.argv[1]](*sys.argv[2:])
