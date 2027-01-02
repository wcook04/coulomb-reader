"""The count A - B = +-1 for a dot and a crossing (detailed version, passages 8.3-8 to 8.3-94), computed.
The numbers h1, h2, h3 below are the harmonic measures omega_1, omega_2, omega_3 of the text. The results are described in 8.3-101 to 8.3-103.

SETTING. S is the unit disk in w, the branch point is w = 0, and the points 1..6 cut the circle into the arcs
pi h2, pi h3, pi h1, pi h2, pi h3, pi h1 for the sides (12),(23),(34),(45),(56),(61); h1 + h2 + h3 = 1.
W = -arg + i log|.| = phi + i rho is holomorphic and is the coordinate of the figures (in radians). Side k lies on
the line phi = p_k + s_k rho in the plane. For y, W is bounded. For u, W = -i log w + V with V bounded, so on the
circle W = theta + V: this is the simple pole at the branch point, and u = exp(-iW) = exp(-iV)/w has no zeros.
Lines: T1: phi = 0 - M rho and e1 - M rho; T2: phi = -k and -k + e2; T3: phi = N rho and e3 + N rho (left and right).
METHOD 1 (straight lines, function F). With pi alpha_k the angle between the two lines at corner k, 0 < alpha_k < 1,
the alpha_k have the sum 2, and Omega = prod (w - w_k)^(-alpha_k) dw is the only differential that is dual to the
problem. With unit normals n_k that turn by -pi alpha_k at corner k, n_k Omega is a positive measure on side k, and
the integral of W Omega gives the only condition for the existence of W:
    F(h) = sum_k int_(side k) (c_k - theta Re n_k) prod_j |w - w_j|^(-alpha_j) dtheta = 0   (no theta-term for y),
c_k = Re(conj(n_k) p_k). F is divided by the total mass. It extends to the sides (36): h2 = 0, (14): h3 = 0 and
(25): h1 = 0 as the same F of the middle component, and near h_k = 1 it has a constant sign. Quadrature: tanh-sinh.
METHOD 2 (also for curves that bend to rays phi = const near u = infinity). W itself is computed by collocation with
corner powers, a polynomial and poles outside the disk, and a Newton iteration. The unknown delta shifts side k by
sg_k delta, so that there is always one solution, and delta = 0 is the condition. For straight lines delta = -F.
SIGNS. An intersection has the sign of det(dF_y, dF_u) in the coordinates (h1, h2). F_y has the same signs on (36)
for both products, and so has F_u, so A and B are counted with matching orientations of the two families.
CHOICE OF LINES. Slope angles uniform in (0.2, 1.3), distances uniform in the ranges in random_lines, seed fixed.
The two EXAMPLES have the same fiber and were picked among such choices because their ends are far from the corners.
Run: python3 hexagon.py check, then table, examples, bent 0, ..., bent 4: each takes about a minute and adds to hexagon.json."""
import json, os, sys
import numpy as np
from scipy.special import expit, ellipk
from scipy.optimize import brentq
import scipy.linalg as sl

T = np.linspace(-4.9, 4.9, 121)
Q0, Q1 = expit(np.pi*np.sinh(T)), expit(-np.pi*np.sinh(T))
QW = Q0*Q1*np.pi*np.cosh(T)*(T[1] - T[0])
SG = np.array([1, 1, -1, -1, -1, 1.])
SIDE = {'(36)': 2, '(14)': 3, '(25)': 1}            # the side is h_j = 0
PRODUCTS = ('t1s', 'st2')

def lines(kind, M, N, e1, e2, e3, k, prod):
    """p, s for the sides (12),(23),(34),(45),(56),(61); for u the later sides are lifted by one turn."""
    t = 2*np.pi if kind == 'u' else 0.
    L, R = -k, -k + e2
    p = [R, e3, e1, L, t, t] if prod == 't1s' else [L, e3, e1, R + t, t, t]
    return dict(p=np.array(p), s=np.array([0, N, -M, 0, N, -M]), pole=float(kind == 'u'))

def Fgaps(g, p, s, sg, pole):
    """F for a batch of arc lengths g (rows, sum 2 pi)."""
    g = np.atleast_2d(g); n = g.shape[1]; tau = np.arctan(s)
    al = [((tau[k] - tau[k-1])/np.pi) % 1 for k in range(n)]
    I = tot = 0
    for k in range(n):
        gk = g[:, k:k+1]; ld = 0
        for j in range(n):          # distance from the quadrature points to corner j, without cancellation
            fw = gk*Q1 + sum((g[:, (k+1+i) % n] for i in range((j-k-1) % n)), np.zeros(len(g)))[:, None]
            bw = gk*Q0 + sum((g[:, (k-1-i) % n] for i in range((k-j) % n)), np.zeros(len(g)))[:, None]
            ld = ld + al[j]*np.log(2*np.sin(np.minimum(fw, bw)/2))
        d = np.exp(-ld)*QW*gk/np.hypot(1, s[k])
        th = g[:, :k].sum(1)[:, None] + gk*Q0
        I = I + (d*sg[k]*(p[k] - pole*th)).sum(1); tot = tot + d.sum(1)
    return I/tot

def gaps(h): return np.pi*np.atleast_2d(h)[:, [1, 2, 0, 1, 2, 0]]
def F(h, pr): return (lambda r: r if np.ndim(h) > 1 else r[0])(Fgaps(gaps(h), pr['p'], pr['s'], SG, pr['pole']))
def edge_h(side, lam):
    """points of a side of the hexagon; lam = h1 on (36) and (14), lam = h2 on (25)"""
    lam = np.asarray(lam, float); z = 0*lam
    return np.stack({2: (lam, z, 1-lam), 3: (lam, 1-lam, z), 1: (z, lam, 1-lam)}[SIDE[side]], -1)
def keep(side): return [i for i in range(6) if i % 3 != {2: 0, 3: 1, 1: 2}[SIDE[side]]]
def Fmid(side, lam, pr):
    k = keep(side); r = Fgaps(gaps(edge_h(side, np.atleast_1d(lam)))[:, k], pr['p'][k], pr['s'][k], SG[k], pr['pole'])
    return r if np.ndim(lam) else r[0]

EXAMPLES = {'y larger': [1.85, 3.5, .24, .11, .58, .65], 'y smaller': [1.35, 1.45, .24, .13, .17, 1.08]}     # M, N, e1, e2, e3, k
EXAMPLE_U = [.55, .39, .61, .29, .65, .4]
GRID = expit(np.linspace(-20, 20, 161))
def ends(pr):
    """all zeros of F on the sides (36),(14),(25): {side: [(lambda, sign of the change)]}"""
    out = {}
    for sd in SIDE:
        v = Fmid(sd, GRID, pr); i = np.where(v[:-1]*v[1:] < 0)[0]
        out[sd] = [(brentq(lambda x: Fmid(sd, x, pr), GRID[j], GRID[j+1], xtol=1e-14), int(np.sign(v[j+1]))) for j in i]
    return out

def trace(pr, en, m=100):
    """The curve F = 0. Its two sides of the hexagon are next to one arc side h_v = 1; go along rays from there."""
    a, b = [SIDE[s] - 1 for s in SIDE if en[s]]; v = 3 - a - b; x = np.linspace(-19, 19, m)
    def H(t):                                          # t has one row for each ray
        h = np.empty(t.shape + (3,)); h[..., v] = t; h[..., a] = (1-t)*expit(x)[:, None]; h[..., b] = (1-t)*expit(-x)[:, None]; return h
    f = lambda t: F(H(t).reshape(-1, 3), pr).reshape(t.shape)
    G = GRID[::4]; y = f(np.tile(G, (m, 1))); ch = y[:, :-1]*y[:, 1:] < 0; i = ch.argmax(1); n = np.arange(m)
    lo, hi, s = G[i][:, None], G[i+1][:, None], np.sign(y[n, i])[:, None]
    for _ in range(48):
        t = (lo + hi)/2; up = f(t)*s > 0; lo, hi = np.where(up, t, lo), np.where(up, hi, t)
    sa, sb = [s for z in (a, b) for s in SIDE if SIDE[s] - 1 == z]
    return np.array([edge_h(sa, en[sa][0][0]), *H((lo + hi)/2)[:, 0], edge_h(sb, en[sb][0][0])]), int(ch.sum(1).max())

def intersections(cy, py, pu, Fu=None):
    """zeros of F_u along the curve of the base, with the sign of det(dF_y, dF_u)"""
    nonlinear = Fu is not None; Fu = Fu or (lambda h: F(h, pu)); c = cy[1:-1]; v = np.array([Fu(h) for h in c]) if nonlinear else Fu(c); out = []
    def on(x, j):                                   # point of the curve between c[j] and c[j+1]
        q = c[j]*(1-x) + c[j+1]*x; d = c[j+1] - c[j]; n = np.array([d[1]-d[2], d[2]-d[0], d[0]-d[1]])
        g = lambda t: F(q + t*n, py); s = .02
        while g(-s)*g(s) > 0 and s > 1e-9: s /= 2
        return q + brentq(g, -s, s, xtol=1e-15)*n if g(-s)*g(s) < 0 else q
    for j in np.where(v[:-1]*v[1:] < 0)[0]:
        h = on(brentq(lambda x: Fu(on(x, j)), 0, 1, xtol=1e-9), j); e = 1e-5*h.min()
        D = [[(f(h + e*np.array(d)) - f(h - e*np.array(d))) for d in ((1, 0, -1), (0, 1, -1))] for f in (lambda q: F(q, py), Fu)]
        out.append((h, int(np.sign(np.linalg.det(np.array(D)/e)))))
    return out

# ---------------------------------------------------------------------------------------------------- method 2
class Direct:
    def __init__(self, h, pr, rays=None, w=.05, side=None):
        """rays: heights above which T1, T2, T3 are vertical (phi = const); side: middle component instead of S"""
        k = keep(side) if side else list(range(6)); self.p, self.s, self.sg, self.pole = pr['p'][k], pr['s'][k], SG[k], pr['pole']
        self.R = np.array([(rays or [np.inf]*3)[(1, 2, 0)[i % 3]] for i in k]); self.w = w
        g = gaps(h)[0, k]; n = len(g); self.th = np.r_[0, np.cumsum(g)]; q = expit(np.linspace(-30, 30, 240))
        tau = np.arctan(self.s); self.al = [((tau[i] - tau[i-1])/np.pi) % 1 for i in range(n)]
        self.k = np.repeat(np.arange(n), len(q)); self.ang = np.concatenate([self.th[i] + g[i]*q for i in range(n)])
        off = [np.concatenate([g[i]*q if i == j else -g[i]*q[::-1] if (i+1) % n == j else self.th[i] + g[i]*q - self.th[j]
               for i in range(n)]) for j in range(n)]
        self.B = self.basis(np.exp(1j*self.ang), [np.expm1(1j*o) for o in off])
        self.c, self.d = np.zeros(self.B.shape[1], complex), 0.
        R = self.R
        for up in ((40, 15, 6, 3, 1.5, .8, .4, .2, .1, 0) if rays else (0,)):   # the bends come down to their heights
            self.R = R + up; r = self.res(self.c, self.d)[0]
            for it in range(25):
                A = (1 + 1j*self.res(self.c, self.d)[1])[:, None]*self.B; m = A.shape[1]; t = 1.
                x = sl.lstsq(np.hstack([A.real, -A.imag, -self.sg[self.k][:, None]]), -r, cond=1e-13, check_finite=False, lapack_driver='gelsy')[0]
                new = lambda t: (self.c + t*(x[:m] + 1j*x[m:-1]), self.d + t*x[-1]); old = np.linalg.norm(r)
                while t > .01 and np.linalg.norm(self.res(*new(t))[0]) > old: t /= 2
                self.c, self.d = new(t); r = self.res(self.c, self.d)[0]
                if np.linalg.norm(r) > .999*old - 1e-9: break
        self.err = np.abs(r).max(); self.W = self.pole*self.ang + self.B@self.c
    def basis(self, w, e):
        x = np.exp(-1.5*np.arange(0, 14))*.5
        return np.stack([w**j for j in range(16)] + [(-e[j])**(self.al[j]+i) for j in range(len(e)) for i in range(5)]
                        + [d/(e[j]-d) for j in range(len(e)) for d in x], -1)
    def res(self, c, d):
        W = self.pole*self.ang + self.B@c; s, z = self.s[self.k], (W.imag - self.R[self.k])/self.w
        z = np.where(np.isfinite(z), z, -1e9)
        f = s*(W.imag - self.w*np.logaddexp(0, z)); return W.real - self.p[self.k] - f - self.sg[self.k]*d, s*expit(-z), W
    def V(self, w):
        w = np.asarray(w, complex); return self.basis(w, [w*np.exp(-1j*t) - 1 for t in self.th[:-1]])@self.c

def check_maps(h, prs):
    """point 5: boundary conditions, corners, pole, zeros and numbers of preimages at an intersection point"""
    out = {}; rng = np.random.default_rng(5)
    for kind, pr in prs.items():
        D = Direct(h, pr); c = np.exp(1j*D.th[:-1]); rad = np.exp(-np.linspace(.4, 24, 15))[:, None, None]
        a = (c*(1 - rad*np.exp(1j*np.linspace(-1.3, 1.3, 4))[:, None])).ravel(); a = np.r_[a, .5*c, .8*c, .8*c*np.exp(.5j), .1, .1j]
        a = a[np.abs(a) < 1]; dist = lambda w: np.abs(w[:, None] - c).min(1); f = (lambda w: D.V(w)) if kind == 'y' else (lambda w: w*np.exp(1j*D.V(w)))     # W, or 1/u
        bd = D.W if kind == 'y' else np.exp(1j*D.W)
        wind = lambda v: int(round(np.angle(np.roll(bd - v, -1)/(bd - v)).sum()/2/np.pi))
        i = np.arange(6); j = i - 1; rho = (pr['p'][i] - pr['p'][j] + pr['pole']*2*np.pi*(i == 0))/(pr['s'][j] - pr['s'][i])
        E = c[:, None]/c - 1; E[i, i] = 0; val = D.basis(c, list(E.T))@D.c
        crn = np.abs(val.imag - rho).max(); hist = {}; bad = 0
        lo, hi = D.W.imag.min(), D.W.imag.max(); L = D.W.real.min(), D.W.real.max()
        for _ in range(40):
            z = rng.uniform(*L) + 1j*rng.uniform(lo - .3, hi + .3); v = z if kind == 'y' else np.exp(1j*z)
            if np.abs(bd - v).min() < .02*max(abs(v), .05): continue
            w = a.copy()                               # preimages by a Newton iteration, starts are dense at corners
            for _ in range(35):
                e = 1e-4*dist(w); fw = f(w); st = (fw - v)*2*e/(f(w + e) - f(w - e))
                w = w - st*np.minimum(1, .4*dist(w)/np.maximum(np.abs(st), 1e-99)); w = np.where(np.abs(w) < 1, w, w/np.abs(w)*(1 - 1e-3*dist(w)))
            r = w[(np.abs(f(w) - v) < 1e-7*max(1, abs(v))) & (np.abs(w) < 1 - 1e-14)]; roots = []
            for x in r:
                if all(abs(x - y) > 1e-3*dist(np.array([x]))[0] for y in roots): roots.append(x)
            n = wind(v); hist[n] = hist.get(n, 0) + 1; bad += n != len(roots)
        out[kind] = dict(delta=float(D.d), boundary_error=float(D.err), corner_error=float(crn), test_values_by_number_of_preimages=hist,
                         values_where_newton_and_winding_disagree=int(bad))
        if kind == 'u': out[kind]['zeros_of_1/u (poles of u)'] = wind(0); out[kind]['|1/u at w=0|'] = float(abs(f(np.array([0j]))[0]))
        if kind == 'u': out[kind]['zeros_of_u'] = wind(0) - 1; out[kind]['max|1/u|'] = float(np.abs(bd).max())
    return out

def random_lines(r):
    y = [*np.tan(r.uniform(.2, 1.3, 2)), *r.uniform(.1, .8, 3)]; u = [*np.tan(r.uniform(.2, 1.3, 2)), *r.uniform(.1, 1.2, 3)]
    return [float(x) for x in y + [y[3] + r.uniform(.1, 1)]], [float(x) for x in u + [u[3] + r.uniform(.1, 1.2)]]

def analyse(ly, lu, curves=False, m=40):
    row = dict(lines_y=dict(zip(('M', 'N', 'e1', 'e2', 'e3', 'k'), ly)), lines_u=dict(zip(('M', 'N', 'e1', 'e2', 'e3', 'k'), lu)))
    for P in PRODUCTS:
        py, pu = lines('y', *ly, P), lines('u', *lu, P); ey, eu = ends(py), ends(pu)
        cy, ny = trace(py, ey, m); cu, nu = trace(pu, eu, m); X = intersections(cy, py, pu)
        near = lambda c: float((c[1] if c[0][1] == 0 else c[-2])[0])
        row[P] = dict(ends_y=ey, ends_u=eu, most_zeros_on_a_ray=[ny, nu], lambda36_from_curve=[near(cy), near(cu)],
                      intersections=[dict(h=h.tolist(), sign=s) for h, s in X], number=sum(s for _, s in X))
        if curves: row[P].update(curve_y=np.round(cy, 9).tolist(), curve_u=np.round(cu, 9).tolist())
    a, b = row['t1s'], row['st2']; row['lambda36_y'], row['lambda36_u'] = a['ends_y']['(36)'][0][0], [z[0] for z in a['ends_u']['(36)']]
    row['A'], row['B'] = a['number'], b['number']; row['A-B'] = row['A'] - row['B']
    big = row['lambda36_y'] > max(row['lambda36_u']); row['order'] = 'y larger' if big else 'y smaller'
    want = {'t1s': ('(36)', '(14)'), 'st2': ('(36)', '(25)')}, {'t1s': ('(36)', '(25)'), 'st2': ('(36)', '(14)')}
    row['agrees'] = bool(all({s for s in SIDE if row[P][e][s]} == set(w[P]) for P in PRODUCTS for e, w in zip(('ends_y', 'ends_u'), want))
        and abs(row['A-B']) == 1 and (row['A'] == 0) == big and (row['B'] == 0) != big and abs(sum(z[1] for z in a['ends_u']['(36)'])) == 1
        and all(abs(b['ends_%s' % c]['(36)'][0][0] - a['ends_%s' % c]['(36)'][0][0]) < 1e-9 for c in 'yu'))
    return row

def bent(ly, lu):
    """The fiber again, with T1 and T3 bent to rays above all intersection points that occur (method 2). The curve
    delta = 0 is followed from (36) to its other end, starting from the straight one, and F_y is evaluated on it.
    Only solutions near delta = 0 are used: for large |delta| the shifted rays let u run to infinity."""
    M, N, e1, e2, e3, k = lu; R = [(e1 + k)/M + .5, np.inf, max(0, (e1 - e3)/(M + N)) + .5]
    row = dict(lines_y=ly, lines_u=lu, T1_ray_above=R[0], T3_ray_above=R[2])
    def zero(f, d):                                    # secant method for f(e).d = 0 from e = 0; returns e and the error
        a, b = 0., d; u, v = f(a), f(b)
        for _ in range(8):
            if abs(v.d) < 1e-7 or v.d == u.d: break
            a, b, u = b, b - v.d*(b - a)/(v.d - u.d), v; v = f(b)
        return b, max(v.err, abs(v.d))
    for P in PRODUCTS:
        py, pu = lines('y', *ly, P), lines('u', *lu, P); eu = ends(pu); c, _ = trace(pu, eu, 40); err = []; z = {}; H = []
        for sd in SIDE:
            for x, _ in eu[sd]:
                e, er = zero(lambda e: Direct(edge_h(sd, x + e), pu, R, w=.12, side=sd), 1e-3*x*(1-x)); z[sd] = x + e; err.append(er)
        c = c[1:-1]; c = c[c.min(1) > 1e-4]; v = 2 if P == 't1s' else 0    # the arc side next to both ends: arc 3 or arc 1
        for h in c[::max(1, len(c)//7)]:
            to = np.eye(3)[v] - h; e, er = zero(lambda e: Direct(h + e*to, pu, R, w=.12), 1e-3*h[v]); H.append(h + e*to); err.append(er)
        o = [s for s in z if s != '(36)'][0]; H = [edge_h('(36)', z['(36)']), *(H if H[0][1] < H[-1][1] else H[::-1]), edge_h(o, z[o])]
        y = np.sign([F(h, py) if min(h) > 0 else Fmid('(36)' if h[1] == 0 else o, h[1] if o == '(25)' and h[1] else h[0], py) for h in H])
        row[P] = dict(ends_u=z, ends_u_straight={s: [x[0] for x in eu[s]] for s in SIDE}, curve_u=np.array(H).tolist(), sign_of_Fy_on_curve=y.tolist(),
                      number=int((y[0] - y[-1])/2), largest_error=float(max(err)))
    row['lambda36_y'] = ends(lines('y', *ly, 't1s'))['(36)'][0][0]; row['A'], row['B'] = row['t1s']['number'], row['st2']['number']; return row

if __name__ == '__main__':
    r = np.random.default_rng(20); L = [random_lines(r) for _ in range(16)]; stage = sys.argv[1]
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hexagon.json'); out = json.load(open(path)) if os.path.exists(path) else {}
    out['coordinates'] = 'h=(h1,h2,h3); side (36) is h2=0 with lambda=h1, (14) is h3=0 with lambda=h1, (25) is h1=0 with lambda=h2'
    def room(t):                                       # distance of the ends from the corners and of E from (36)_y
        z = [x[0] for P in PRODUCTS for e in ('ends_y', 'ends_u') for s in SIDE for x in t[P][e][s]]
        return min([min(x, 1-x) for x in z] + [abs(t['lambda36_y'] - t['lambda36_u'][0])])
    def pick(o): return sorted((i for i in range(len(L)) if out['table'][i]['order'] == o), key=lambda i: -room(out['table'][i]))
    if stage == 'check':                               # known answers: a rectangle (elliptic K) and the regular hexagon
        x = ends(lines('y', 1, 1, .3, .2, .5, .9, 't1s'))['(36)'][0][0]; q = np.sin(np.pi*x/2)**2; f = F([1/3]*3, lines('y', 3**.5, 3**.5, .3, .2, .5, .9, 't1s'))
        out['checks'] = {'rectangle 5:3, K/K_prime at the computed lambda': ellipk(q)/ellipk(1-q), 'regular hexagon, F and exact': [f, (.2 + .25 - .15)/4]}; print(out['checks'])
    if stage == 'table':
        out['table'] = [analyse(*l) for l in L]; cnt = {}
        for t in out['table']: print(t['order'], 'lam_y %.4f lam_u %s' % (t['lambda36_y'], np.round(t['lambda36_u'], 4)), 'A,B', t['A'], t['B'], t['agrees'], '%.3f' % room(t),
            'most zeros on a ray', [t[P]['most_zeros_on_a_ray'] for P in PRODUCTS])
        for _ in range(300):                           # zeros on (36) for many fibers: (their number, their signed number)
            v = np.sign(Fmid('(36)', GRID, lines('u', *random_lines(r)[1], 't1s'))); k = 'number %d, signed %d' % ((np.diff(v) != 0).sum(), (v[-1]-v[0])/2); cnt[k] = cnt.get(k, 0) + 1
        out['zeros_on_36_for_300_fibers'] = cnt; print(cnt)
    if stage == 'examples':
        out['examples'] = {}
        for o, ly in EXAMPLES.items():
            x = analyse(ly, EXAMPLE_U, curves=True, m=100); assert x['order'] == o; P = 't1s' if x['A'] else 'st2'; prs = {'y': lines('y', *ly, P), 'u': lines('u', *EXAMPLE_U, P)}
            x.update(maps_at_intersection=dict(product=P, **check_maps(np.array(x[P]['intersections'][0]['h']), prs))); out['examples'][o] = x
            print(o, x['agrees'], x['lines_y'], x['lines_u'], [x[P]['intersections'] for P in PRODUCTS], json.dumps(x['maps_at_intersection']))
    if stage == 'bent':
        n = int(sys.argv[2]); i = ['example y larger', 'example y smaller', *[pick(o)[0] for o in ('y larger', 'y smaller')], pick('y larger')[1]][n]
        b = dict(choice=i, **(bent(*L[i]) if n > 1 else bent(list(EXAMPLES.values())[n], EXAMPLE_U))); print(i, {k: b[k] for k in ('lambda36_y', 'A', 'B')}, [{k: x for k, x in b[P].items() if k != 'curve_u'} for P in PRODUCTS])
        out['fiber_with_rays'] = [x for x in out.get('fiber_with_rays', []) if x['choice'] != i] + [b]
    json.dump(out, open(path, 'w'), indent=1)
