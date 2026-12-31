// Where the cards and the lines go. The component measures how high each card is at its width, and everything else is decided here, so that
// it can be tested without a browser. Lines run level and upright in the room between cards and turn with rounded corners.
export interface Size { w: number; h: number }
export interface Box extends Size { x: number; y: number }
type Point = [x: number, y: number];
export interface Wire { from: string; to: string; points: Point[]; /** This piece is dashed: the text does not cite the use. */ dashed?: boolean; /** The line ends here with an arrowhead. */ head?: boolean }
export interface Layout { w: number; h: number; boxes: Record<string, Box>; wires: Wire[] }

/** A line of straight runs with its corners rounded. After the Frontier Essay Reader. */
export function rounded(points: readonly Point[], radius = 8): string {
  const kept = points.filter((p, i) => i === 0 || Math.hypot(p[0] - points[i - 1][0], p[1] - points[i - 1][1]) > 0.5), n = (v: number) => v.toFixed(1);
  let d = `M${n(kept[0][0])} ${n(kept[0][1])}`;
  for (let i = 1; i < kept.length; i++) {
    const [x, y] = kept[i], next = kept[i + 1];
    if (!next) return `${d} L${n(x)} ${n(y)}`;
    const [px, py] = kept[i - 1], back = Math.hypot(x - px, y - py), on = Math.hypot(next[0] - x, next[1] - y), r = Math.min(radius, back / 2, on / 2);
    d += ` L${n(x - ((x - px) / back) * r)} ${n(y - ((y - py) / back) * r)} Q${n(x)} ${n(y)} ${n(x + ((next[0] - x) / on) * r)} ${n(y + ((next[1] - y) / on) * r)}`;
  }
  return d;
}
const clamp = (v: number, least: number, most: number) => Math.max(least, Math.min(most, v));
const sum = (v: number[]) => v.reduce((a, b) => a + b, 0);

/* ---- One statement, what it uses and what uses it ---- */

/** "wide": three columns. "pairs": one under the other, the cards two in a row. "stack": one column. */
export interface Shape { kind: "wide" | "pairs" | "stack"; w: number; card: number; subject: number; gap: number }
export const INDENT = 34;
export function shapeOf(w: number, before: number, after: number): Shape {
  if (w >= 760) {
    const gap = clamp(w * 0.075, 56, 84), both = before > 0 && after > 0;
    const card = both ? Math.min(360, (w - 2 * gap) / 3) : Math.min(440, (w - gap) / 2);
    return { kind: "wide", w, card, subject: card, gap };
  }
  if (w >= 500) return { kind: "pairs", w, card: (w - 48) / 2, subject: Math.min(w, 440), gap: 48 };
  return { kind: "stack", w, card: w - INDENT, subject: w, gap: 0 };
}
export interface Item { key: string; h: number; dashed?: boolean; /** How far down the card its line is. In the middle, if not given. */ at?: number }
export interface Side { /** The box of the words over the cards. */ head: Size; items: Item[] }
const USES = "head-uses", USED = "head-used", SUBJECT = "subject";
const HEAD = 9; // the room that an arrowhead needs in front of a card

export function placeAround(s: Shape, room: number, before: Side, subject: number, after: Side): Layout {
  const boxes: Record<string, Box> = {}, wires: Wire[] = [];
  /** A use, from a card to the statement or from the statement to a card. The end at the card is a piece of its own when it is dashed, and turns the corner. */
  const wire = (item: Item, toSubject: boolean, run: Point[]) => {
    const [from, to] = toSubject ? [item.key, SUBJECT] : [SUBJECT, item.key];
    // Where no use of a side is named in the text, no part of its lines is whole.
    if (!item.dashed || run.length < 3 || (toSubject ? before : after).items.every((i) => i.dashed)) return void wires.push({ from, to, points: run, dashed: item.dashed, head: true });
    // `run` goes from user to used or the other way, but its short level piece is always at the card.
    const [card, turn, on] = toSubject ? run : [...run].reverse(), rest = toSubject ? run.slice(2) : run.slice(0, -2);
    const past: Point = [turn[0], Number.isNaN(on[1]) ? turn[1] + 12 : turn[1] + clamp(on[1] - turn[1], -12, 12)];
    if (toSubject) wires.push({ from, to, points: [card, turn, past], dashed: true }, { from, to, points: [past, ...rest], head: true });
    else wires.push({ from, to, points: [...rest, past] }, { from, to, points: [past, turn, card], dashed: true, head: true });
  };
  if (s.kind === "wide") {
    const height = (side: Side, gap: number) => side.items.length === 0 ? 0 : side.head.h + 8 + sum(side.items.map((i) => i.h)) + gap * (side.items.length - 1);
    const gapOf = (side: Side) => clamp((room - height(side, 0)) / (side.items.length + 1), 12, 40);
    const gaps = [gapOf(before), gapOf(after)], heights = [height(before, gaps[0]), height(after, gaps[1])], h = Math.max(room, subject, ...heights), mid = room >= subject ? room / 2 : h / 2;
    const cols = (before.items.length ? 1 : 0) + 1 + (after.items.length ? 1 : 0), left = (s.w - (cols * s.card + (cols - 1) * s.gap)) / 2, middle = before.items.length ? left + s.card + s.gap : left;
    // In a drawing that is higher than the pane the statement stays where the pane shows it first.
    boxes[SUBJECT] = { x: middle, y: mid - subject / 2, w: s.card, h: subject };
    [before, after].forEach((side, k) => {
      if (!side.items.length) return;
      const x = k === 0 ? left : middle + s.card + s.gap;
      let y = Math.max(0, mid - heights[k] / 2);
      // The card nearest to the middle stands level with the statement where only a small step would be left in its line.
      let at = y + side.head.h + 8, step = Infinity;
      for (const item of side.items) { const d = mid - (at + (item.at ?? item.h / 2)); if (Math.abs(d) < Math.abs(step)) step = d; at += item.h + gaps[k]; }
      if (Math.abs(step) < 48 && y + step >= 0 && y + step + heights[k] <= h) y += step;
      boxes[k === 0 ? USES : USED] = { x, y, ...side.head };
      y += side.head.h + 8;
      for (const item of side.items) {
        boxes[item.key] = { x, y, w: s.card, h: item.h };
        const own = y + (item.at ?? item.h / 2), level = Math.abs(own - mid) < 14 ? mid : own, turn = k === 0 ? x + s.card + s.gap * 0.42 : x - s.gap * 0.42;
        wire(item, k === 0, k === 0 ? [[x + s.card, level], [turn, level], [turn, mid], [middle, mid]] : [[middle + s.card, mid], [turn, mid], [turn, level], [x, level]]);
        y += item.h + gaps[k];
      }
    });
    return { w: s.w, h, boxes, wires };
  }
  // One under the other. In pairs a trunk runs down between the two columns, and in a stack down the left.
  const pairs = s.kind === "pairs", trunk = pairs ? s.w / 2 : 13;
  const columns = (side: Side) => {
    const cols: Item[][] = pairs && side.items.length > 1 ? [[], []] : [[]], tall = cols.map(() => 0);
    for (const item of side.items) { const c = tall.length > 1 && tall[1] + 4 < tall[0] ? 1 : 0; cols[c].push(item); tall[c] += item.h + 12; }
    return cols;
  };
  const sides = [columns(before), columns(after)], full = (side: Side, cols: Item[][], gap: number) => side.items.length ? side.head.h + 7 + Math.max(...cols.map((c) => sum(c.map((i) => i.h)) + gap * (c.length - 1))) : 0;
  const least = full(before, sides[0], 0) + full(after, sides[1], 0) + subject, joints = sum(sides.map((c, k) => ([before, after][k].items.length ? Math.max(...c.map((x) => x.length - 1)) : 0))), breaks = (before.items.length ? 1 : 0) + (after.items.length ? 1 : 0);
  // The room that is left goes between the cards, and twice as much round the statement.
  const share = (room - least) / Math.max(1, joints + 2 * breaks + 1), gap = clamp(share, 10, 26), round = clamp(share * 2, 26, 56), used = least + joints * gap + breaks * round, h = Math.max(room, used);
  let y = (h - used) / 2;
  [before, after].forEach((side, k) => {
    if (k === 1) { boxes[SUBJECT] = { x: (s.w - s.subject) / 2, y, w: s.subject, h: subject }; y += subject + round; }
    if (!side.items.length) return;
    const cols = sides[k], one = cols.length === 1, x0 = !pairs ? INDENT : one ? (s.w - s.card) / 2 : 0;
    boxes[k === 0 ? USES : USED] = { x: x0, y, ...side.head };
    const top = y + side.head.h + 7;
    let end = top;
    cols.forEach((col, c) => {
      let at = top;
      const x = c === 0 ? x0 : s.w - s.card;
      for (const item of col) {
        boxes[item.key] = { x, y: at, w: s.card, h: item.h };
        // Seen from the trunk, two cards at one height have lines that meet in it.
        const edge = c === 0 && pairs ? x + s.card : x, mid = at + (item.at ?? item.h / 2);
        end = Math.max(end, at + item.h);
        if (pairs && one && col.length === 1) wire(item, k === 0, k === 0 ? [[trunk, at + item.h], [trunk, at + item.h + round]] : [[trunk, boxes[SUBJECT].y + subject], [trunk, at]]);
        else wire(item, k === 0, k === 0 ? [[edge, mid], [trunk, mid], [trunk, NaN]] : [[trunk, boxes[SUBJECT].y + subject], [trunk, mid], [edge, mid]]);
        at += item.h + gap;
      }
    });
    y = end + (k === 0 ? round : 0);
  });
  // The lines from above end on the statement, whose place is known only now.
  for (const w of wires) w.points = w.points.map(([x, v]) => [x, Number.isNaN(v) ? boxes[SUBJECT].y : v]);
  return { w: s.w, h, boxes, wires };
}

/* ---- The main line ---- */

/** Statements next to each other in the order share a row while none of them uses another, and at most `most` of them. */
export function rowsOf(line: string[], uses: [string, string][], most: number): string[][] {
  const rows: string[][] = [];
  for (const id of line) {
    const row = rows.at(-1);
    if (row && row.length < most && !row.some((x) => uses.some(([a, b]) => a === x && b === id))) row.push(id);
    else rows.push([id]);
  }
  return rows;
}
export interface LineShape { rows: string[][]; w: number; /** The width of a card in each row. */ cards: number[]; gap: number; lanes?: Lanes }
interface Net { ends: { from: string; to: string }[]; first: number; last: number; side: 0 | 1; lane: number }
interface Lanes { nets: Net[]; gutter: [number, number] }
const LANE = 9, FIRST = 15;

export function shapeOfLine(w: number, line: string[], uses: [string, string][]): LineShape {
  const most = w < 540 ? 1 : w < 800 ? 2 : w < 1040 ? 3 : 4, rows = rowsOf(line, uses, most);
  if (most === 1) {
    const lanes = lanesOf(line, uses);
    return { rows, w, cards: rows.map(() => w - lanes.gutter[0] - lanes.gutter[1]), gap: 0, lanes };
  }
  const gap = w < 800 ? 40 : 44;
  // A row with fewer cards has wider ones, so that a sentence takes fewer lines there. Beside a row stays room for the lines that pass it.
  return { rows, w, cards: rows.map((r) => Math.min(400, (w - (r.length + 1) * gap + 24) / r.length)), gap };
}

/** In one column a use of the next statement is a short line between the cards. The others run beside the cards, those of one statement together. */
function lanesOf(line: string[], uses: [string, string][]): Lanes {
  const at = (id: string) => line.indexOf(id), far = uses.filter(([a, b]) => at(b) - at(a) > 1), into = new Map<string, number>(), nets = new Map<string, Net>();
  for (const [, b] of far) into.set(b, (into.get(b) ?? 0) + 1);
  for (const [from, to] of far) {
    const key = into.get(to)! > 2 ? `to ${to}` : `from ${from}`, n = nets.get(key) ?? { ends: [], first: at(from), last: at(to), side: 0, lane: 0 };
    n.ends.push({ from, to }); n.first = Math.min(n.first, at(from)); n.last = Math.max(n.last, at(to));
    nets.set(key, n);
  }
  const taken: [Net[], Net[]] = [[], []], all = [...nets.values()].sort((a, b) => a.last - a.first - (b.last - b.first) || a.first - b.first);
  for (const n of all) {
    const lane = (side: 0 | 1) => { let l = 0; while (taken[side].some((o) => o.lane === l && o.first <= n.last && n.first <= o.last)) l++; return l; };
    n.side = lane(1) < lane(0) ? 1 : 0; n.lane = lane(n.side); taken[n.side].push(n);
  }
  const gutter = (side: Net[]) => (side.length ? FIRST + Math.max(...side.map((n) => n.lane)) * LANE + 3 : 0);
  return { nets: all, gutter: [gutter(taken[0]), gutter(taken[1])] };
}

export function placeLine(s: LineShape, room: number, uses: [string, string][], heights: Record<string, number>): Layout {
  return s.lanes ? placeOne(s, s.lanes, room, uses, heights) : placeRows(s, room, uses, heights);
}

function placeOne(s: LineShape, lanes: Lanes, room: number, uses: [string, string][], heights: Record<string, number>): Layout {
  const line = s.rows.flat(), boxes: Record<string, Box> = {}, wires: Wire[] = [], total = sum(line.map((id) => heights[id])), gap = clamp((room - total) / (line.length - 1), 15, 34), used = total + gap * (line.length - 1), h = Math.max(room, used);
  let y = (h - used) / 2;
  for (const id of line) { boxes[id] = { x: lanes.gutter[0], y, w: s.cards[0], h: heights[id] }; y += heights[id] + gap; }
  for (const [from, to] of uses) if (line.indexOf(to) - line.indexOf(from) === 1) { const a = boxes[from], x = a.x + 26; wires.push({ from, to, points: [[x, a.y + a.h], [x, boxes[to].y]], head: true }); }
  // The lines at one side of a card: those that come in above, those that go out below, evenly apart.
  const ends = new Map<string, string[]>(), port = (id: string, side: 0 | 1, name: string) => {
    const all = ends.get(`${id} ${side}`)!, b = boxes[id], step = Math.min(14, (b.h - 16) / Math.max(1, all.length - 1));
    return b.y + b.h / 2 + (all.indexOf(name) - (all.length - 1) / 2) * step;
  };
  const add = (id: string, side: 0 | 1, name: string) => { const k = `${id} ${side}`, all = ends.get(k) ?? []; if (!all.includes(name)) all.push(name); ends.set(k, all); };
  const nets = lanes.nets.map((n, i) => ({ ...n, name: String(i) }));
  for (const n of nets) for (const e of n.ends) add(e.to, n.side, `in ${n.name}`);
  for (const n of nets) for (const e of n.ends) add(e.from, n.side, `out ${n.name}`);
  for (const n of nets) for (const { from, to } of n.ends) {
    const b = boxes[from], edge = n.side ? b.x + b.w : b.x, x = n.side ? edge + FIRST + n.lane * LANE : edge - FIRST - n.lane * LANE;
    const a = port(from, n.side, `out ${n.name}`), z = port(to, n.side, `in ${n.name}`);
    wires.push({ from, to, points: [[edge, a], [x, a], [x, z], [edge, z]], head: true });
  }
  return { w: s.w, h, boxes, wires };
}

function placeRows(s: LineShape, room: number, uses: [string, string][], heights: Record<string, number>): Layout {
  const { rows, gap } = s, rowOf = new Map(rows.flatMap((r, i) => r.map((id) => [id, i] as const))), boxes: Record<string, Box> = {};
  rows.forEach((row, i) => { const left = (s.w - row.length * s.cards[i] - (row.length - 1) * gap) / 2; row.forEach((id, k) => { boxes[id] = { x: left + k * (s.cards[i] + gap), y: 0, w: s.cards[i], h: heights[id] }; }); });
  const centre = (id: string) => boxes[id].x + boxes[id].w / 2;
  /** The free strips of a row: beside its first and last card, and between two cards. */
  const strips = rows.map((row) => { const all: [number, number][] = [[0, boxes[row[0]].x]]; row.forEach((id, k) => { const b = boxes[id]; all.push([b.x + b.w, k + 1 < row.length ? boxes[row[k + 1]].x : s.w]); }); return all; });

  // Each use passes the rows between its ends through the strips that cost it the least way. Uses of one statement share a strip where they can.
  interface Path { from: string; to: string; via: number[] }
  const order = [...uses].sort((a, b) => rowOf.get(a[1])! - rowOf.get(a[0])! - (rowOf.get(b[1])! - rowOf.get(b[0])!)), load = new Map<string, Set<string>>(), paths: Path[] = [];
  for (const [from, to] of order) {
    const a = rowOf.get(from)!, b = rowOf.get(to)!;
    let ways: { cost: number; x: number; via: number[] }[] = [{ cost: 0, x: centre(from), via: [] }];
    for (let r = a + 1; r < b; r++) ways = strips[r].map(([l, rr], k) => {
      const who = load.get(`${r} ${k}`) ?? new Set<string>(), others = who.size - (who.has(from) ? 1 : 0), full = (others + 1) * LANE + 14 > rr - l;
      return ways.map((w) => { const x = clamp(w.x, l + 10, rr - 10); return { cost: w.cost + Math.abs(x - w.x) + others * 12 + (who.has(from) ? -20 : 0) + (full ? 1e4 : 0), x, via: [...w.via, k] }; }).reduce((p, q) => (q.cost < p.cost ? q : p));
    });
    const best = ways.reduce((p, q) => (q.cost + Math.abs(q.x - centre(to)) < p.cost + Math.abs(p.x - centre(to)) ? q : p));
    best.via.forEach((k, i) => { const key = `${a + 1 + i} ${k}`; load.set(key, (load.get(key) ?? new Set()).add(from)); });
    paths.push({ from, to, via: best.via });
  }
  // In a strip each statement has its own upright line, in the order of where the lines come from.
  const passX = (r: number, k: number, from: string) => { const all = [...load.get(`${r} ${k}`)!].sort((p, q) => centre(p) - centre(q)), [l, rr] = strips[r][k], step = Math.min(12, (rr - l - 16) / Math.max(1, all.length - 1)); return (l + rr) / 2 + (all.indexOf(from) - (all.length - 1) / 2) * step; };
  // Where the lines arrive at the top of a card: under the way that they come, and clear of every other upright line of that channel.
  const xs = paths.map((p) => { const a = rowOf.get(p.from)!; return [centre(p.from), ...p.via.map((k, i) => passX(a + 1 + i, k, p.from))]; });
  const upright: { x: number; net: string }[][] = rows.map(() => []); // by channel, the one under each row
  paths.forEach((p, i) => { const a = rowOf.get(p.from)!; xs[i].forEach((x, j) => { upright[a + j].push({ x, net: p.from }); if (j) upright[a + j - 1].push({ x, net: p.from }); }); });
  for (const id of rows.flat()) {
    const into = paths.map((p, i) => ({ p, i })).filter(({ p }) => p.to === id).sort((m, n) => xs[m.i].at(-1)! - xs[n.i].at(-1)!), b = boxes[id], c = rowOf.get(id)! - 1;
    into.forEach(({ p, i }, k) => {
      const want = into.length === 1 ? clamp(xs[i].at(-1)!, b.x + 18, b.x + b.w - 18) : centre(id) + (k - (into.length - 1) / 2) * Math.min(34, (b.w - 40) / (into.length - 1));
      const free = (x: number) => x >= b.x + 14 && x <= b.x + b.w - 14 && upright[c].every((o) => (o.net === p.from ? Math.abs(o.x - x) < 0.5 || Math.abs(o.x - x) > 16 : Math.abs(o.x - x) >= 10));
      let x = want;
      for (let d = 0; d < b.w && !free(x); d++) x = want + (d % 2 ? 1 : -1) * Math.ceil(d / 2) * 2;
      xs[i].push(x); upright[c].push({ x, net: p.from });
    });
  }
  // In a channel each statement has one level line. Their order is the one with the fewest crossings.
  interface Run { net: string; tops: number[]; ends: number[]; l: number; r: number }
  const channels = rows.slice(0, -1).map((_, c) => {
    const runs = new Map<string, Run>();
    paths.forEach((p, i) => { const j = c - rowOf.get(p.from)!; if (j < 0 || j + 1 >= xs[i].length) return; const run = runs.get(p.from) ?? { net: p.from, tops: [], ends: [], l: Infinity, r: -Infinity }, [x, z] = [xs[i][j], xs[i][j + 1]]; run.tops.push(x); run.ends.push(z); run.l = Math.min(run.l, x, z); run.r = Math.max(run.r, x, z); runs.set(p.from, run); });
    const level = [...runs.values()].filter((r) => r.r - r.l > 0.5);
    const inside = (x: number, r: Run) => x > r.l - 5 && x < r.r + 5, cost = (up: Run, low: Run) => [...new Set(up.ends)].filter((x) => inside(x, low)).length + [...new Set(low.tops)].filter((x) => inside(x, up)).length;
    let best = level, least = Infinity;
    const all = (done: Run[], rest: Run[], so: number) => { if (so >= least) return; if (!rest.length) { least = so; best = done; return; } for (const r of rest) all([...done, r], rest.filter((x) => x !== r), so + sum(done.map((u) => cost(u, r)))); };
    all([], level, 0);
    // Lines that do not lie over each other share a height.
    const tracks: Run[][] = [];
    for (const r of best) { let t = tracks.length; while (t > 0 && tracks[t - 1].every((o) => o.r + 14 < r.l || r.r + 14 < o.l)) t--; (tracks[t] ??= []).push(r); }
    return { tracks: new Map(tracks.flatMap((t, i) => t.map((r) => [r.net, i] as const))), n: tracks.length };
  });
  const need = channels.map((c) => Math.max(26, 22 + c.n * LANE + HEAD)), tall = rows.map((r) => Math.max(...r.map((id) => heights[id]))), least = sum(tall) + sum(need), extra = clamp((room - least) / channels.length, 0, 46), h = Math.max(room, least + extra * channels.length);
  let y = (h - least - extra * channels.length) / 2;
  const top: number[] = [], bottom: number[] = [];
  rows.forEach((row, i) => { for (const id of row) { boxes[id].y = y; boxes[id].h = tall[i]; } top.push(y); y += tall[i]; bottom.push(y); y += (need[i] ?? 0) + extra; });
  const wires = paths.map((p, i): Wire => {
    const a = rowOf.get(p.from)!, points: Point[] = [[xs[i][0], bottom[a]]];
    for (let j = 0; j + 1 < xs[i].length; j++) {
      const c = a + j, t = channels[c].tracks.get(p.from), end = top[c + 1];
      if (t !== undefined) { const mid = (bottom[c] + end - HEAD + 3) / 2 + (t - (channels[c].n - 1) / 2) * LANE; points.push([xs[i][j], mid], [xs[i][j + 1], mid]); }
      points.push([xs[i][j + 1], end]);
    }
    return { from: p.from, to: p.to, points, head: true };
  });
  return { w: s.w, h, boxes, wires };
}

/* ---- What must not happen ---- */

/** Cards that lie over each other or outside the drawing, and lines that cross a card or lie along another line. */
export function faults(l: Layout): string[] {
  const out: string[] = [], all = Object.entries(l.boxes);
  all.forEach(([a, p], i) => {
    if (p.x < -0.5 || p.y < -0.5 || p.x + p.w > l.w + 0.5 || p.y + p.h > l.h + 0.5) out.push(`${a} is outside`);
    for (const [b, q] of all.slice(i + 1)) if (p.x < q.x + q.w - 0.5 && q.x < p.x + p.w - 0.5 && p.y < q.y + q.h - 0.5 && q.y < p.y + p.h - 0.5) out.push(`${a} over ${b}`);
  });
  const runs = l.wires.flatMap((w) => w.points.slice(1).map((p, i) => ({ w, a: w.points[i], b: p })));
  for (const { w, a, b } of runs) {
    const [x0, x1] = [Math.min(a[0], b[0]), Math.max(a[0], b[0])], [y0, y1] = [Math.min(a[1], b[1]), Math.max(a[1], b[1])];
    if (![x0, x1, y0, y1].every(Number.isFinite)) out.push(`${w.from} to ${w.to} has no place`);
    if (x0 < -0.5 || x1 > l.w + 0.5) out.push(`${w.from} to ${w.to} is outside`);
    for (const [k, q] of all) if (x0 < q.x + q.w - 1 && x1 > q.x + 1 && y0 < q.y + q.h - 1 && y1 > q.y + 1) out.push(`${w.from} to ${w.to} crosses ${k}`);
  }
  runs.forEach((r, i) => { for (const o of runs.slice(i + 1)) {
    if (o.w.from === r.w.from || o.w.to === r.w.to) continue;
    for (const k of [0, 1] as const) { const m = (1 - k) as 0 | 1; if (Math.abs(r.a[k] - r.b[k]) < 0.5 && Math.abs(o.a[k] - o.b[k]) < 0.5 && Math.abs(r.a[k] - o.a[k]) < 3 && Math.min(Math.max(r.a[m], r.b[m]), Math.max(o.a[m], o.b[m])) - Math.max(Math.min(r.a[m], r.b[m]), Math.min(o.a[m], o.b[m])) > 2) out.push(`${r.w.from} to ${r.w.to} lies along ${o.w.from} to ${o.w.to}`); }
  } });
  return [...new Set(out)];
}
