#!/usr/bin/env python3
r"""The way of the moving point in a figure: tools/live.py NAME [FOLDER]  ->  edition/figures/NAME.live.json

A figure often shows one boundary or one path in several panels. On the website a point moves along it in all panels at once. Its way is drawn in
NAME.tex itself, with the same formulas as the visible lines, by paths with the style `live`. They are invisible in the figure and its PDF:
    \draw[live=b/s1] (p1) -- (p2);            panel b, the side after stop 1. Any helper that takes a style works too: \flatlag[live=b/s1]{...}
    \draw[live=a/c2] (0.65,1.2) -- (0.65,2.4);       panel a, while the point rests at stop 2 in the other panels, here along a strand
A piece is drawn in the direction of the movement. One that is cut at a dashed side may come in several parts, in any order.
Two points in one panel: call them b1 and b2. Where a panel has no piece for a side or a stop, its point waits.
NAME.json then has an entry "live":
    "live": {"name": "the boundary of $\\mathcal S$", "closed": true, "sheets": 2,
             "stops": [{"n": "1", "say": "$1\\in\\mathcal T_1\\cap\\mathcal T_2$"}, ...], "sides": [{"role": "lagtwo", "say": "$\\mathcal T_2$, from $1$ to $2$"}, ...]}
`sides[k]` follows `stops[k]`; an open path has one side less than stops. "sheets": 2 says that two points half the way apart lie over one point of a
disk; the second is then shown too. This tool compiles the figure once more with the ways visible, takes them from the SVG, puts them
together and checks: every side joins its two stops, the stops lie on marks of the figure, and the way lies on its lines.
"""
import json, math, os, pathlib, re, subprocess, sys, tempfile, xml.etree.ElementTree as ET
name = sys.argv[1]; F = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else pathlib.Path(__file__).resolve().parent.parent/"edition/figures"
info = json.loads((F/f"{name}.json").read_text()).get("live") or sys.exit(f"{name}.json has no entry live"); bad = []
N = "{http://www.w3.org/2000/svg}"
def mat(s):
    m = [1, 0, 0, 1, 0, 0]
    if s and (g := re.match(r"matrix\(([^)]*)\)", s)): m = [float(x) for x in re.split(r"[ ,]+", g[1].strip())]
    return m
def mul(a, b): return [a[0]*b[0]+a[2]*b[1], a[1]*b[0]+a[3]*b[1], a[0]*b[2]+a[2]*b[3], a[1]*b[2]+a[3]*b[3], a[0]*b[4]+a[2]*b[5]+a[4], a[1]*b[4]+a[3]*b[5]+a[5]]
def put(m, p): return (m[0]*p[0]+m[2]*p[1]+m[4], m[1]*p[0]+m[3]*p[1]+m[5])
def lines(d, m):
    """The path as polylines in the units of the page."""
    t = re.findall(r"[MLCZHV]|-?[\d.]+(?:e-?\d+)?", d); out = []; i = 0; cur = None; op = None
    def num(k):
        nonlocal i
        v = [float(x) for x in t[i:i+k]]; i += k; return v
    while i < len(t):
        if t[i].isalpha(): op = t[i]; i += 1
        if op == "M": cur = tuple(num(2)); out.append([cur]); op = "L"
        elif op == "L": cur = tuple(num(2)); out[-1].append(cur)
        elif op == "C":
            a, b, c, e, x, y = num(6); p = cur
            for k in range(1, 17): u = k/16; v = 1-u; out[-1].append((v**3*p[0]+3*v*v*u*a+3*v*u*u*c+u**3*x, v**3*p[1]+3*v*v*u*b+3*v*u*u*e+u**3*y))
            cur = (x, y)
        elif op == "Z": out[-1].append(out[-1][0]); cur = out[-1][0]; op = None
        else: raise SystemExit(f"path command {op}")
    return [[put(m, p) for p in l] for l in out if len(l) > 1]
def cut(line, box):
    """The parts of a polyline inside a rectangle."""
    if not box: return [line]
    x0, y0, x1, y1 = box; out = [[]]
    for p, q in zip(line, line[1:]):
        a, b = 0.0, 1.0; dx, dy = q[0]-p[0], q[1]-p[1]
        for e, f in ((-dx, p[0]-x0), (dx, x1-p[0]), (-dy, p[1]-y0), (dy, y1-p[1])):
            if abs(e) < 1e-12:
                if f < -1e-6: a = 2
            elif e < 0: a = max(a, f/e)
            else: b = min(b, f/e)
        if a >= b: out.append([]); continue
        s, e = (p[0]+a*dx, p[1]+a*dy), (p[0]+b*dx, p[1]+b*dy)
        if not out[-1] or math.dist(out[-1][-1], s) > 1e-3: out.append([s])
        out[-1].append(e)
    return [l for l in out if len(l) > 1 and sum(math.dist(*x) for x in zip(l, l[1:])) > 0.3]
def walk(svg):
    """Every path with its colours or classes, its polylines on the page, and the rectangle that cuts it."""
    root = ET.parse(svg).getroot(); clip = {}
    for c in root.iter(N+"clipPath"):
        pts = [p for x in c.iter(N+"path") for l in lines(x.get("d"), mat(x.get("transform"))) for p in l]
        pts += [(float(x.get("x", 0))+a*float(x.get("width")), float(x.get("y", 0))+b*float(x.get("height"))) for x in c.iter(N+"rect") for a in (0, 1) for b in (0, 1)]
        if pts: clip[c.get("id")] = (min(p[0] for p in pts), min(p[1] for p in pts), max(p[0] for p in pts), max(p[1] for p in pts))
    def go(e, m, box):
        if e.tag in (N+"defs", N+"clipPath"): return
        if c := re.search(r"#([\w-]+)", e.get("clip-path") or ""):
            b = clip.get(c[1]); box = b if not box else (max(box[0], b[0]), max(box[1], b[1]), min(box[2], b[2]), min(box[3], b[3])) if b else box
        m2 = mul(m, mat(e.get("transform")))
        if e.tag == N+"path": yield e, lines(e.get("d"), m2), box
        for x in e: yield from go(x, m2, box)
    return root, list(go(root, [1, 0, 0, 1, 0, 0], None))
with tempfile.TemporaryDirectory() as d:
    D = pathlib.Path(d); (D/"live.tex").write_text(r"\def\LIVE{}\input{"+name+"}"); [os.symlink(f, D/f.name) for f in F.iterdir() if f.suffix in (".tex", ".sty")]
    p = subprocess.run(["tectonic", "live.tex", "--only-cached", "--keep-logs", "--chatter", "minimal", "--outdir", d], cwd=d, capture_output=True, text=True, timeout=240)
    if p.returncode: sys.exit(p.stderr[-1500:])
    names = {int(a): (b, c) for a, b, c in re.findall(r"LIVE (\d+) (\S+) (\S+)", (D/"live.log").read_text(errors="replace"))}
    subprocess.run(["pdftocairo", "-svg", "live.pdf", "live.svg"], cwd=d, check=True); root, all_ = walk(D/"live.svg")
    box = [float(x) for x in root.get("viewBox").split()]
mine, shown = walk(F/f"{name}.svg"); want = [float(x) for x in mine.get("viewBox").split()]
if any(abs(a-b) > 0.6 for a, b in zip(box, want)): bad.append(f"the figure has the size {want[2:]} and its copy with the ways {box[2:]}. Draw the figure again with tools/fig.sh first")
got = {}
for e, ls, b in all_:
    c = re.match(r"rgb\(([\d.]+)%, ([\d.]+)%, ([\d.]+)%\)", e.get("stroke") or "")
    if not c: continue
    r, g, bl = (round(float(x)*2.55) for x in c.groups())
    if bl != 253: continue
    got.setdefault(names[g*250+r], []).extend(x for l in ls for x in cut(l, b))
def chain(parts):
    """Parts that are cut at a dashed side follow each other at the same height."""
    if len(parts) < 2: return parts
    left = parts[:]; near = lambda a, b: abs(a[1]-b[1]) < 0.25
    first = [p for p in left if not any(q is not p and near(q[-1], p[0]) for q in left)] or left[:1]; out = [first[0]]; left.remove(first[0])
    while left:
        nxt = min(left, key=lambda q: (round(abs(q[0][1]-out[-1][-1][1]), 1), math.dist(q[0], out[-1][-1]))); out.append(nxt); left.remove(nxt)
    return out
stops, sides = info["stops"], info["sides"]; n = len(stops)
if len(sides) != n-(not info.get("closed")): bad.append(f"{n} stops and {len(sides)} sides")
panels = sorted({k[0] for k in got}); tracks = []
marks = [(sum(q[0] for q in l)/len(l), sum(q[1] for q in l)/len(l)) for e, ls, _ in shown if re.search(r"\bf-(ink|dot|mark|lag)", e.get("class") or "") for l in ls]
seg = [(a, b) for e, ls, c in shown if re.search(r"\bs-", e.get("class") or "") for l0 in ls for l in cut(l0, c) for a, b in zip(l, l[1:])]
def off(p):
    best = 1e9
    for a, b in seg:
        dx, dy = b[0]-a[0], b[1]-a[1]; L = dx*dx+dy*dy; t = 0 if L == 0 else max(0, min(1, ((p[0]-a[0])*dx+(p[1]-a[1])*dy)/L)); best = min(best, math.hypot(p[0]-a[0]-t*dx, p[1]-a[1]-t*dy))
    return best
for P in panels:
    way = {k: chain(v) for (q, k), v in got.items() if q == P}
    for k in way:
        if not re.fullmatch(r"[sc]\d+", k) or not 1 <= int(k[1:]) <= (len(sides) if k[0] == "s" else n): bad.append(f"{P}/{k}: there is no such side or stop")
    order = [x for i in range(1, n+1) for x in (f"c{i}", f"s{i}") if x in way]
    for a, b in zip(order, order[1:]+(order[:1] if info.get("closed") else [])):
        e, s = way[a][-1][-1], way[b][0][0]
        if math.dist(e, s) > 1.2 and abs(e[1]-s[1]) > 1.2: print(f"   {P}: a jump of {math.dist(e, s):.0f} units from the end of {a} to the start of {b}")
    for k, v in way.items():
        pts = [p for l in v for p in l[::max(1, len(l)//12)]]; far = max(off(p) for p in pts)
        if far > 2.5: bad.append(f"{P}/{k} leaves the lines of the figure by {far:.1f} units")
        if k[0] == "s" and marks:
            for what, p in (("start", v[0][0]), ("end", v[-1][-1])):
                if (m := min(math.dist(p, q) for q in marks)) > 2.5: print(f"   {P}/{k}: no mark of the figure within {m:.1f} units of its {what}")
    def thin(l):
        out = [l[0]]
        for p in l[1:-1]:
            if math.dist(p, out[-1]) >= 2: out.append(p)
        return [[round(x, 1) for x in p] for p in out+[l[-1]]]
    tracks.append({"panel": P, "way": {k: [thin(l) for l in way[k]] for k in order}})
if bad: sys.exit("\n".join(f"- {b}" for b in bad))
(F/f"{name}.live.json").write_text(json.dumps({**info, "box": [round(x, 2) for x in want], "tracks": tracks}, ensure_ascii=False, separators=(",", ":"))+"\n")
print(f"{name}: {n} stops, panels {', '.join(panels)}, {sum(len(l) for t in tracks for v in t['way'].values() for l in v)} points")
