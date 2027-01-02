#!/usr/bin/env python3
"""Build both texts of the edition for the website, each from a copy in a temporary folder:

    tools/layers.py [short] [full] [--no-pdf | --only-pdf]      without a name, both

short   edition/short  -> web/public/data/funnel.json, web/content/changes.json, web/public/funnel.pdf, the drawings in web/public/figures
full    edition        -> web/public/data/full/N.json (the passages of Section N by id, read by the tab "Detailed version"), web/public/full.pdf
Then the two are joined. A passage of the funnel edition whose detailed version has the same words loses the tab. The words that name a step of
the detailed version become links to the tab, and the links inside the detailed version lead to the places of the funnel edition.
Both use tools/text.py and tools/pdf.sh, and the authors' text (web/public/data/original.json), which is built first if it is missing. `--no-pdf` keeps the PDFs of the last run, from which the passages have their page numbers, and `--only-pdf` builds nothing else.
"""
import json, os, pathlib, re, shutil, subprocess, sys, tempfile, time
R = pathlib.Path(__file__).resolve().parent.parent; WEB = R/"web"; args = sys.argv[1:]; pdf, only = "--no-pdf" not in args, "--only-pdf" in args
names = [a for a in args if not a.startswith("--")] or ["short", "full"]; layer = ""   # the text that is being built
(WEB/"public/figures").mkdir(parents=True, exist_ok=True)
def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env={**os.environ, "EDITION": layer}); out = (p.stdout+p.stderr).replace(str(cwd)+"/", "").strip()
    if out: print("\n".join("   "+l[:300] for l in out.splitlines()[:60]))
    if p.returncode: sys.exit(f"stopped at: {' '.join(map(str, cmd)).replace(str(cwd)+'/', '')}")
def copy_of(layer, S):
    """A folder with the form of the project, in which this text stands where the tools look for it."""
    src = R/"edition/short" if layer == "short" else R/"edition"
    (S/"tools").mkdir(); [shutil.copy(f, S/"tools") for f in (R/"tools").iterdir() if f.is_file()]
    os.symlink(R/"paper", S/"paper"); E = S/"edition"; E.mkdir()
    for f in (R/"edition").iterdir():
        if f.name not in ("sections", "changes", "short"): os.symlink(f, E/f.name)
    for a, b in (("parts", "sections/parts"), ("changes", "changes/parts")) if layer == "short" else (("sections/parts", "sections/parts"), ("changes/parts", "changes/parts")):
        (E/b).mkdir(parents=True); [shutil.copy(f, E/b) for f in (src/a).iterdir() if f.is_file()]
    W = S/"web"; (W/"public/data").mkdir(parents=True); (W/"public/figures").mkdir(); (W/"content").mkdir(); shutil.copy(WEB/"public/data/original.json", W/"public/data")
    for n in ("node_modules", "scripts", "package.json", "src", "tools"): os.symlink(WEB/n, W/n)
    run([sys.executable, S/"tools/renumber.py", E/"sections/parts"], S)
    run([sys.executable, S/"tools/join.py"], S)
    if not pdf and (old := WEB/("public/funnel.pdf" if layer == "short" else "public/full.pdf")).exists(): shutil.copy(old, W/"public/funnel.pdf")
    return W
if not (WEB/"public/data/original.json").exists(): run([sys.executable, R/"tools/text.py", "original"], R)   # a new checkout: the authors' text first
for layer in names:
    t = time.time(); print(f"{layer}:")
    with tempfile.TemporaryDirectory(prefix="edition-") as d:
        S = pathlib.Path(d).resolve(); W = copy_of(layer, S)
        if pdf: run(["bash", S/"tools/pdf.sh"], S); shutil.copy(W/"public/funnel.pdf", WEB/("public/funnel.pdf" if layer == "short" else "public/full.pdf"))
        if only: print(f"   {time.time()-t:.0f} s"); continue
        run([sys.executable, S/"tools/text.py", "funnel"], S)
        text = json.loads((W/"public/data/funnel.json").read_text())
        if layer == "short":
            shutil.copy(W/"public/data/funnel.json", WEB/"public/data"); shutil.copy(W/"content/changes.json", WEB/"content")
            [shutil.copy(f, WEB/"public/figures") for f in (W/"public/figures").glob("*.svg")]
        else:
            out = WEB/"public/data/full"; shutil.rmtree(out, ignore_errors=True); out.mkdir(parents=True); by = {}
            for s in text["sections"]:
                for p in s["passages"]:
                    if p["kind"] != "ref": by.setdefault(p["id"].split("-")[0].split(".")[0].replace("abstract", "0"), {})[p["id"]] = {k: p[k] for k in ("kind", "what", "n", "name", "proves", "label", "html", "drawings", "page") if p.get(k)}
            for n, ps in by.items(): (out/f"{n}.json").write_text(json.dumps(ps, ensure_ascii=False, separators=(",", ":"))+"\n")
            [shutil.copy(f, WEB/"public/figures") for f in (W/"public/figures").glob("*.svg")]
            print("   full: "+", ".join(f"{n}: {len(ps)}" for n, ps in sorted(by.items())))
    print(f"   {time.time()-t:.0f} s")
def words(h): return re.findall(r"[^\W_]+", re.sub(r"<[^>]*>", " ", re.sub(r'<annotation.*?</annotation>', " ", h)))
def close(h, i):
    """Where the span that begins before i ends."""
    d = 1
    for m in re.finditer(r"<(/?)span\b[^>]*>", h[i:]):
        d += -1 if m[1] else 1
        if not d: return i+m.start(), i+m.end()
    raise SystemExit("a span is not closed: "+h[i-40:i+60])
def linked(h, id, on):
    """The words of \\full[ID]{...} as a link to the tab, at that passage of the detailed version, without other links inside, or as plain words where the tab has nothing."""
    out, i = "", 0
    while m := re.compile(r'<span class="full"(?: data-from="([^"]*)")?>').search(h, i):
        k, j = m.span(); a, b = close(h, j); w = re.sub(r"</?a\b[^>]*>", "", h[j:a])
        if m[1] and on and m[1] not in on: raise SystemExit(f"{id}: \\full[{m[1]}] names no passage of the detailed version that this passage has: {', '.join(on)}")
        out += h[i:k]+(f'<a class="full" href="#/{id}?t=full{"&amp;f="+m[1] if m[1] else ""}">{w}</a>' if on else w); i = b
    return out+h[i:]
def join():
    C, G = WEB/"public/data/funnel.json", WEB/"content/changes.json"; D = WEB/"public/data/full"
    if not (C.exists() and G.exists() and D.exists()): return print("one of the two texts is not built yet, so they are not joined")
    text, ch = json.loads(C.read_text()), json.loads(G.read_text()); full = {f.stem: json.loads(f.read_text()) for f in D.glob("*.json")}
    ps = [p for s in text["sections"] for p in s["passages"] if p["kind"] != "ref"]; flat = {i: x for v in full.values() for i, x in v.items()}
    miss = [(k, i) for k, v in ch.items() for i in v.get("full", []) if i not in flat]; place, same = {}, 0
    for p in ps:
        for i in ch[p["id"]].get("full", []): place.setdefault(i, p["id"])
    for p in ps:
        f = [flat[i] for i in ch[p["id"]].get("full", []) if i in flat]
        if f and words(p["html"]) == [w for x in f for w in words(x["html"])]: ch[p["id"]].pop("full"); same += 1
        p["html"] = linked(p["html"], p["id"], ch[p["id"]].get("full"))
    # A place of the detailed version is where the funnel edition says the same: the statement with that label, the passage that names it, or the last one before it.
    label = {p["label"]: p["id"] for p in ps if p.get("label")}; last, to = ps[0]["id"], {}
    for n in sorted(full, key=int):
        for i, x in full[n].items(): last = to[i] = label.get(x.get("label")) or place.get(i) or last
    ids = {p["id"] for p in ps}|{s["id"] for s in text["sections"]}
    # A link keeps the passage that it was made for in data-at, because the texts are also joined again when only one of them is new.
    def there(m): at = m[2] or m[1]; go = to.get(at, at); return f'href="#/{go}"'+(f' data-at="{at}"' if go != at else "")
    lost = set()
    for v in full.values():
        for x in v.values():
            x["html"] = re.sub(r'href="#/([^"?]+)"(?: data-at="([^"]*)")?', there, x["html"]); lost |= {m for m in re.findall(r'href="#/([^"?]+)"', x["html"]) if m not in ids and not m.startswith("ref-")}
    # A link that names a statement or a figure of the funnel edition leads to it.
    named = {(p["what"], p["n"]): p["id"] for p in ps if p.get("what") and p.get("n")}; wrong, right = [], 0
    for i, h in [(p["id"], p["html"]) for p in ps]+[(i, x["html"]) for v in full.values() for i, x in v.items()]:
        for go, what, n in re.findall(r'<a class="ref" href="#/([^"?]+)"[^>]*>([A-Z][a-z]+?)s?[ \xa0]([0-9]+(?:\.[0-9]+)?[a-z]?)</a>', h):
            if (what, n) in named: right += 1; named[what, n] != go and wrong.append(f"{i}: {what} {n} leads to {go}")
    print(f"{right} links that name a statement or a figure read, {len(wrong)} of them lead elsewhere")
    small = lambda x: json.dumps(x, ensure_ascii=False, separators=(",", ":"))+"\n"
    C.write_text(small(text)); G.write_text(small(ch)); [(D/f"{n}.json").write_text(small(v)) for n, v in full.items()]
    print(f"joined: {sum(bool(v.get('full')) for v in ch.values())} of {len(ps)} passages have a detailed version, {same} have the same words in both; {sum(p['html'].count('class=\"full\"') for p in ps)} links to it")
    for name, x in (("passages of the detailed version that the funnel edition names are missing", miss), ("links of the detailed version lead nowhere", sorted(lost)), ("links lead to another place than they name", wrong)):
        if x: print(f"{len(x)} {name}: {x[:20]}")
    sys.exit(bool(miss or lost or wrong))
if not only: join()
