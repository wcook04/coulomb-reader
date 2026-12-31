"""svg_roles.py IN.svg figstyle.sty OUT.svg: give every coloured mark the class of its role, and drop the fixed size.

figstyle.sty names its colours with \\definecolor{role}{HTML}{RRGGBB}. pdftocairo writes them back as rgb(r%, g%, b%). A mark whose colour
is not a role is an error, so that nothing in a figure is left without a name."""
import re, sys
src, style, out = sys.argv[1:]
roles = {}
for name, hexa in re.findall(r"^\s*\\definecolor\{([\w-]+)\}\{HTML\}\{([0-9A-Fa-f]{6})\}", open(style).read(), re.M):
    if hexa.lower() in roles: sys.exit(f"{name} and {roles[hexa.lower()]} have the same colour {hexa}")
    roles[hexa.lower()] = name
s = open(src).read()
unknown = set()
def role(rgb):
    v = [min(255, round(float(x.strip().rstrip("%")) * 2.55)) for x in rgb.split(",")]
    for h, n in roles.items():
        if all(abs(int(h[i:i + 2], 16) - c) <= 1 for i, c in zip((0, 2, 4), v)): return n
    unknown.add("#%02x%02x%02x" % tuple(v)); return "unknown"
def tag(m):
    t, cls = m[0], []
    for a in ("fill", "stroke"):
        k = re.search(a + r'="rgb\(([^)]*)\)"', t)
        # ink-b has the class of ink, for the colour, and its own.
        if k: n, p = role(k[1]), a[0] + "-"; cls += [p + x for x in dict.fromkeys((n.split("-")[0], n))]; t = t.replace(k[0], "", 1)
    return re.sub(r"^<(\w+)", lambda q: f'<{q[1]} class="{" ".join(cls)}"', t) if cls else t
s = re.sub(r"<(?:path|g|use|rect|circle|polygon|line|ellipse)\b[^>]*>", tag, s)
if unknown: sys.exit("colours that figstyle.sty does not name: " + ", ".join(sorted(unknown)))
s = re.sub(r"<\?xml[^>]*\?>\s*", "", s); s = re.sub(r'(<svg\b[^>]*?) width="[^"]*" height="[^"]*"', r"\1", s, count=1)
open(out, "w").write(s)
