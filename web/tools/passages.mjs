// Run against a locally served build. SITE defaults to the development server (tools/browser.mjs).
// node tools/passages.mjs [passage-id ...] checks both texts, then a selection on a phone.
import { readFileSync } from "node:fs";
import { open, SITE } from "./browser.mjs";

const read = (file) => JSON.parse(readFileSync(new URL(file, import.meta.url), "utf8"));
const { records, original, graph } = read("../content/joined.json");
const ids = process.argv.slice(2);
const seen = new Set(), faults = [];
const extra = new Map();
for (const [owner, { note }] of Object.entries(records)) for (const point of note.points) {
  for (const id of Object.keys(point.originalWords ?? {})) if (original[id] !== owner) {
    if (!extra.has(id)) extra.set(id, new Set());
    extra.get(id).add(owner);
  }
}
const target = (to, version) => version === "original" && records[to]
  ? records[to].originals.find((id) => original[id] === to) ?? to : to;
const cards = (version) => new Map(graph.nodes.map((n) => {
  if (version === "original" && n.name.startsWith("Section ") && target(n.id, version) === n.id) {
    const first = `o${n.section}-1`;
    if (original[first]) return [n.id, first];
  }
  const cited = /^\[(\d+)/.exec(n.name)?.[1];
  return [n.id, n.at ?? (n.cited ? (cited ? `ref-${cited}` : null) : n.id)];
}));
const byEdition = { funnel: cards("funnel"), original: cards("original") };
const figures = new Map(read("../public/data/funnel.json").sections.flatMap((s) => s.passages.filter((p) => p.kind === "figure").map((p) => [p.id, p.drawings])));
const passages = (version) => read(`../public/data/${version}.json`).sections.flatMap((s) => s.passages).filter((p) => p.kind !== "ref").map(({ id }) => {
  const own = version === "original" ? original[id] : id, row = records[own];
  if (!row) throw Error(`No note for ${id}`);
  const owners = [own, ...(extra.get(id) ?? [])];
  const ties = owners.flatMap((owner) => records[owner].note.points.flatMap((p, i) => {
    const anchored = id === own || !!p.originalWords?.[id];
    if (!anchored && owner !== own) return [];
    const key = owner === own ? `${id}~${i}` : `${id}~${owner}~${i}`;
    const item = records[owner].lean.find((l) => l.name === p.lean?.name);
    return [{ key, anchored, point: `${owner}~${i}`, name: item?.name, to: item?.to }];
  })).sort((a, b) => Number(b.anchored) - Number(a.anchored));
  const uses = graph.edges.filter((e) => e.to === own).length, usedBy = graph.edges.filter((e) => e.from === own).length;
  const destinations = graph.edges.filter((e) => e.from === own || e.to === own).map((e) => byEdition[version].get(e.from === own ? e.to : e.from));
  const symbols = owners.flatMap((k) => (records[k].note.symbols ?? []).map((s) => target(s.id, version)));
  const guide = row.note.guide?.at(-1);
  const labels = guide && figures.get(own)?.map((d) => read(`../../edition/figures/${d.name}.json`).alt);
  return { id, own, questions: row.note.rows?.length ?? 0, ties, symbols, destinations, uses, usedBy, labels, guide: guide?.light };
});
const phone = (all) => {
  const wanted = new Set(["abstract-1", "abstract-2", "1.2-6", "1.2-8", "1.2-9", "1.1.1-1", "5.2-15", "1-4", "8.3-21", "8.3-24"]);
  for (const p of all) if (records[p.own].note.points.some((x) => (x.originalWords?.[p.id] ?? x.words ?? "").match(/\$[^$]{40,}\$/))) wanted.add(p.own);
  for (const key of [(p) => p.uses + p.usedBy, (p) => p.ties.length, (p) => p.symbols.length]) {
    for (const p of all.toSorted((a, b) => key(b) - key(a)).slice(0, 4)) wanted.add(p.own);
  }
  return all.filter((p, i) => wanted.has(p.own) || i % 29 === 0);
};

// Exercise the real React controls in batches. As in check.mjs, yield to the browser between
// presses. Only wait for a frame when a panel is still loading or the graph is being measured.
async function examine(rows) {
  const problems = [], totals = { passages: 0, questions: 0, answerLinks: 0, leanLinks: 0, phrases: 0, definitions: 0, formulas: 0, figures: 0, reasons: 0, declarations: 0 };
  const byId = (id) => document.getElementById(id);
  const until = async (test) => {
    const end = performance.now() + 1500;
    while (!test() && performance.now() < end) await new Promise(requestAnimationFrame);
    return test();
  };
  const press = async (el) => {
    if (!el) throw Error("missing control");
    el.click();
    await Promise.resolve();
  };
  for (const { id, own, questions, ties, symbols, destinations, uses, usedBy, labels, guide } of rows) {
    const report = (what) => problems.push(`${id} ${what}`);
    try {
      const block = byId(`p-${id}`);
      if (!block) throw Error("missing passage");
      await press(block.querySelector(".blk__n"));
      await press(byId("tab-note"));
      const body = byId("notes"), pane = body.closest(".pane");
      const find = (sel) => body.querySelector(sel), all = (sel) => [...body.querySelectorAll(sel)];
      const fit = (where) => {
        const overflow = body.scrollWidth - body.clientWidth;
        const wide = [...body.querySelectorAll(".gr__card,.ln-cell,.ln-line,.bullets li,.ask__a,.ln-notes li,.ln-quote,.places a")].find((e) => e.scrollWidth > e.clientWidth + 3);
        if (overflow > 2 || wide) report(`${where} overflow ${Math.max(overflow, wide ? wide.scrollWidth - wide.clientWidth : 0)}px ${wide?.className || ""} ${wide?.textContent?.slice(0, 70) ?? ""}`);
      };
      if (pane.dataset.at !== id || !block.hasAttribute("data-lit") || !find(".note")) throw Error("wrong selection");
      totals.passages++;
      fit("explanation");
      // Long formulae in a closed answer are absent from the DOM. Check the
      // actual pane after opening each question, including on the authors’ page.
      const checkDefinitions = (container, where) => {
        const links = container?.querySelectorAll(".rd-def") ?? [];
        for (const a of links) {
          if (!symbols.some((id) => a.hash === "#/" + id)) report(`unknown definition in ${where}: ${a.hash}`);
          if (a.parentElement.closest("a,button,[role=button]")) report(`nested definition in ${where}`);
        }
        return links.length;
      };
      const buttons = all(".ask__q");
      if (buttons.length !== questions) report("wrong number of follow-up questions");
      const checkAnswerAddress = (expected, where) => {
        const [path, query] = location.hash.split("?");
        if (path !== `#/${id}` || new URLSearchParams(query).get("a") !== expected) {
          report(`wrong address for ${where}: ${location.hash}`);
        }
      };
      for (const [index, button] of buttons.entries()) {
        const answer = () => button.parentElement.querySelector(".ask__a");
        const label = `answer ${index + 1}`;
        if (answer()) {
          checkAnswerAddress(null, `automatic ${label}`);
          await press(button);
          if (answer()) report(`could not close automatic ${label}`);
          checkAnswerAddress(null, `closed automatic ${label}`);
        }
        await press(button);
        const content = answer();
        if (button.getAttribute("aria-expanded") !== "true" || !content?.innerText.trim()) report(`missing ${label}`);
        checkAnswerAddress(`${own}~${index}`, label);
        if (content?.querySelector(".katex-error")) report(`bad formula in ${label}`);
        totals.answerLinks += checkDefinitions(content, label);
        fit(label);
        await press(button);
        if (button.getAttribute("aria-expanded") !== "false" || answer()) report(`could not close ${label}`);
        checkAnswerAddress(null, `closed ${label}`);
        totals.questions++;
      }
      if (guide?.length && labels?.length) {
        const redrawn = id.startsWith("o"), figure = redrawn ? find(".note__redrawn") : block;
        if (!figure || !await until(() => !figure.querySelector("[data-waiting]"))) throw Error("missing redrawing");
        const actual = [...figure.querySelectorAll(".drawing")].map((d) => d.getAttribute("aria-label"));
        if (actual.length !== labels.length || labels.some((label, i) => !label || label !== actual[i])) report("wrong figure description");
        if (redrawn) {
          const step = all(".step__n").at(-1);
          body.scrollTop = body.scrollHeight;
          await press(step);
          const bounds = body.getBoundingClientRect();
          const roles = guide.flatMap((role) => [`.s-${role}`, `.f-${role}`]).join(", ");
          const visible = [...figure.querySelectorAll(roles)].some((e) => {
            const b = e.getBoundingClientRect();
            return (b.width || b.height) && b.bottom > bounds.top && b.top < bounds.bottom;
          });
          if (!visible || step.getAttribute("aria-pressed") !== "true") report("pressed guide leaves its drawing out of sight");
          await press(step);
          body.scrollTop = 0;
        }
        totals.figures++;
      }
      const definitions = all(".note__symbols a");
      for (const target of new Set(symbols)) if (!definitions.some((a) => a.hash === `#/${target}`)) report(`missing definition ${target}`);
      totals.definitions += definitions.length;
      for (const link of block.querySelectorAll(".rd-def")) if (!definitions.some((a) => a.hash === link.hash)) report(`unknown symbol ${link.hash}`);
      const formulas = [...block.querySelectorAll(".rd-symbols")];
      const groups = new Set(formulas.map((f) => f.dataset.defs));
      for (const group of groups) if (formulas.filter((f) => f.tabIndex === 0 && f.dataset.defs === group).length !== 1) report(`expected one keyboard stop for definition set ${group}`);
      if (block.querySelector('a [role="button"], [role="button"] a, [role="button"] [role="button"]')) report("nested interactions");
      for (const formula of formulas) {
        if (!formula.querySelector(".katex-mathml")) report("missing accessible formula");
        await press(formula);
        const matches = definitions.flatMap((a, i) => a.closest("[data-match]") ? [i] : []);
        if (!matches.length || matches.join() !== formula.dataset.defs || !definitions.every((a) => a.isConnected)) report("wrong definition selection");
        totals.formulas++;
      }
      const points = all(".bullets > [data-note]");
      if (!points.length || !block.querySelector(".rd-words")) report("missing highlighted words");
      for (const { key, anchored, to } of ties) {
        const point = points.find((e) => e.dataset.note === key);
        if (!point) { report(`missing explanation ${key}`); continue; }
        const phrase = block.querySelector(`[data-note="${key}"]`);
        if (!!phrase !== anchored) report(`wrong edition or missing words ${key}`);
        if (point.querySelector(".note__edition")?.textContent !== (anchored ? undefined : "Funnel edition")) report(`wrong explanation label ${key}`);
        if (anchored && !block.querySelector(`[data-note="${key}"][role="button"][tabindex="0"]`)) report(`no keyboard action ${key}`);
        if (phrase) {
          point.dispatchEvent(new MouseEvent("mouseover", { bubbles: true }));
          if (!phrase.hasAttribute("data-on")) report(`unlit ${key}`);
          totals.phrases++;
        }
        if (!to || !point.querySelector(".note__lean")) report(`missing declaration ${key}`);
      }
      const lean = points.map((e) => e.dataset.note);
      if (lean.join() !== ties.map((t) => t.key).join()) report("wrong phrase order");
      for (const key of lean) {
        const phrase = block.querySelector(`[data-note="${key}"][role="button"][tabindex="0"]`);
        const button = find(`.bullets [data-note="${key}"] .note__lean`) ?? find(`.ln-choose [data-note="${key}"]`);
        const menu = find(".ln-current");
        if (!phrase && menu?.offsetWidth && button?.closest(".ln-choose") && !button.offsetWidth) await press(menu);
        await press(phrase ?? button);
        const quote = find(".ln-quote"), source = find(".ln-acts a");
        if (quote?.dataset.note !== key || !find(".ln-code") || all(".ln-notes li").length < 2) report(`incomplete Lean reading ${key}`);
        if (phrase && !phrase.hasAttribute("data-picked")) report(`wrong highlight ${key}`);
        if (find(".ln-choose") && find('.ln-choose [aria-pressed="true"]')?.dataset.note !== key) report(`wrong Lean selection ${key}`);
        const tie = ties.find((t) => t.key === key);
        const [path, query] = location.hash.split("?");
        const selection = new URLSearchParams(query);
        if (path !== `#/${id}` || selection.get("t") !== "lean" || selection.get("p") !== tie?.point) {
          report(`wrong address for ${key}: ${location.hash}`);
        }
        if (tie && (source?.getAttribute("href") !== tie.to || source?.origin !== location.origin || !find(".ln-code")?.getAttribute("aria-label")?.endsWith(tie.name) || !source.textContent.includes(source.hash.slice(2)))) report(`wrong Lean source ${key}`);
        if (tie && !!find(".ln-edition") === tie.anchored) report(`wrong quotation label ${key}`);
        totals.leanLinks += checkDefinitions(find(".ln-notes"), key);
        fit(`Lean ${key}`);
        totals.declarations++;
      }
      await press(byId("tab-graph"));
      if (!await until(() => find(".gr__lines") && find(".gr__subject"))) throw Error("graph did not settle");
      const count = (name) => Number(find(`[data-box="head-${name}"] span`)?.textContent ?? 0);
      if (!uses && !usedBy || count("uses") !== uses || count("used") !== usedBy) report(`graph counts ${count("uses")}/${count("used")}, expected ${uses}/${usedBy}`);
      const targets = [];
      const check = (cards) => {
        for (const c of cards) {
          targets.push(c.dataset.destination ?? null);
          if (!c.querySelector(".gr__why")?.textContent.trim()) report(`missing reason ${c.querySelector(".gr__name")?.textContent}`);
          totals.reasons++;
        }
        return cards.length;
      };
      fit("graph");
      let displayed = check(all(".gr__card:not(.gr__subject,.gr__open)"));
      for (const button of all(".gr__open")) {
        await press(button);
        displayed += check(all(".gr__members .gr__card"));
        fit("expanded graph");
      }
      if (targets.sort().join() !== destinations.sort().join()) report("incorrect graph targets");
      if (displayed !== uses + usedBy) report(`read ${displayed} of ${uses + usedBy} reasons`);
      await press(byId("tab-note"));
    } catch (e) { report(e.message); }
  }
  return { problems, totals };
}

// Use Playwright for a few complete journeys after verifying every target in the batches.
// An added explanation can take the reader into the other text. Back must restore the exact
// selection and the tab in the authors’ paper, including on a phone.
async function journeys(page, version, rows, mobile) {
  // Theorem 1.7 has a display in both editions. In §1.1.1 some expressions contain several defined letters.
  const checks = [
    ["1.2-6", ".rd-symbols[tabindex='0']", "Enter"],
    ["1.1.1-1", ".rd-symbols[tabindex='0'][data-defs*=',']", "Space"],
  ];
  for (const [own, selector, key] of checks) {
    const row = rows.find((r) => r.own === own);
    if (!row) continue;
    const formula = page.locator(`[id="p-${row.id}"] ${selector}`).first();
    const expected = await formula.getAttribute("data-defs");
    if (mobile) {
      await page.locator(".pane__close").click();
      await page.locator(".pane").waitFor({ state: "hidden" });
      await formula.evaluate((el) => el.scrollIntoView({ block: "center" }));
      await formula.tap();
    } else {
      await formula.focus();
      await page.keyboard.press(key);
    }
    const pane = page.locator(`.pane[data-at="${row.id}"][data-tab="note"] #notes`);
    await pane.locator(".note__symbols [data-match] a").first().waitFor();
    await page.waitForFunction(({ id, expected, mobile }) => {
      const root = document.querySelector(`.pane[data-at="${id}"] #notes`);
      if (!root) return false;
      const matched = [...root.querySelectorAll(".note__symbols li")].flatMap((el, i) => el.hasAttribute("data-match") ? [i] : []);
      const first = root.querySelector(".note__symbols [data-match] a");
      if (matched.join() !== expected || !first || (!mobile && document.activeElement !== first)) return false;
      const a = first.getBoundingClientRect(), b = root.getBoundingClientRect();
      return a.top >= b.top - 2 && a.top < b.bottom - 8;
    }, { id: row.id, expected, mobile });
  }
  const theorem = rows.find((r) => r.own === "1.2-6");
  if (mobile && theorem) {
    await page.locator(`[id="p-${theorem.id}"] .blk__n`).evaluate((el) => el.click());
    await page.locator("#tab-lean").tap();
    const current = page.locator(".ln-current"), key = theorem.ties.at(-1).key;
    await current.focus();
    await page.keyboard.press("Enter");
    await page.keyboard.press("Tab");
    if (!await page.locator(".ln-choose button:focus").count()) throw Error("Lean choices not reachable by keyboard");
    await page.keyboard.press("Escape");
    await page.locator('.ln-current[aria-expanded="false"]:focus').waitFor();
    await current.tap();
    await page.locator(`.ln-choose [data-note="${key}"]`).tap();
    await page.locator(`.ln-quote[data-note="${key}"]`).waitFor();
    const reading = await page.locator(".ln-notes").evaluate((el) => {
      const b = el.closest("#notes").getBoundingClientRect();
      return el.getBoundingClientRect().top < b.bottom - 10 && !document.querySelector(".ln-choose").offsetWidth;
    });
    if (!reading) throw Error("the phone selector obscures the Lean reading");
    await page.locator("#tab-note").tap();
  }
  const source = rows.find((r) => r.own === "abstract-2");
  if (!source) return;
  const root = `.pane[data-at="${source.id}"]`;
  await page.locator(`[id="p-${source.id}"] .blk__n`).evaluate((el) => el.click());
  await page.locator("#tab-note").click();
  const phrase = page.locator(`[id="p-${source.id}"] .rd-words[role="button"][tabindex="0"]`).first();
  const key = await phrase.getAttribute("data-note");
  await phrase.focus();
  await page.keyboard.press("Enter");
  await page.locator(`${root} .ln-quote[data-note="${key}"]`).waitFor();
  await page.locator("#tab-note").click();
  const examples = (list) => {
    const groups = new Map();
    for (const id of list.filter(Boolean)) if (records[id] || original[id]) groups.set(records[target(id, version)] ? "funnel" : "original", id);
    return [...groups.values()];
  };
  const thereAndBack = async (element, to, tab) => {
    const at = target(to, version);
    try {
      await element.click();
      await page.locator(`.pane[data-at="${at}"]`).waitFor();
      await page.locator(".topbar__back").click();
      await page.locator(`${root}[data-tab="${tab}"]`).waitFor();
    } catch (e) {
      throw Error(`${source.id} → ${at} (${tab}), now ${page.url()}: ${e.message}`);
    }
  };
  for (const id of examples(source.symbols)) {
    await thereAndBack(page.locator(`.note__symbols a[href="#/${id}"]`).first(), id, "note");
  }
  await page.locator("#tab-graph").click();
  for (const id of examples(source.destinations)) {
    const card = page.locator(`.gr__card[data-destination="${id}"]`).first();
    await page.locator(".gr__lines").waitFor();
    const buttons = await page.locator(".gr__open").all();
    for (const b of buttons) {
      if (await card.count()) break;
      await b.click();
    }
    await thereAndBack(card, id, "graph");
  }
}

// Reopen a shared, non-first comparison in the author's order as well as the funnel edition.
async function shareComparison(page, rows) {
  const theorem = rows.find((r) => r.own === "1.2-6");
  if (!theorem) return;
  const key = `${theorem.id}~2`, expected = "1.2-6~2";
  await page.goto(`${SITE}#/${theorem.id}`, { waitUntil: "domcontentloaded" });
  await page.locator(`.bullets [data-note="${key}"] .note__lean`).click();
  const quote = page.locator(`.pane[data-at="${theorem.id}"][data-tab="lean"] .ln-quote[data-note="${key}"]`);
  await quote.waitFor();
  const chosen = new URLSearchParams(new URL(page.url()).hash.split("?")[1]);
  if (chosen.get("t") !== "lean" || chosen.get("p") !== expected) throw Error("comparison missing from the address");
  await page.reload({ waitUntil: "domcontentloaded" });
  await quote.waitFor();
  await page.locator(`[id="p-${theorem.id}"] .rd-words[data-note="${key}"][data-picked]`).first().waitFor();
  // An unknown passage leaves the pane following the text. Ignore a stray point
  // even if it happens to name a comparison in the abstract at the reading line.
  if (theorem.id === "1.2-6" && page.viewportSize().width === 1440) {
    await page.goto("about:blank");
    await page.goto(`${SITE}#/missing-passage?t=lean&p=abstract-2~1`, { waitUntil: "domcontentloaded" });
    await page.locator('.pane[data-at="abstract-2"] .ln-quote[data-note="abstract-2~0"]').waitFor();
  }
}

async function shareAnswer(page, version, rows, mobile) {
  const source = rows.find((r) => r.own === "abstract-2");
  if (!source) return;
  const hash = () => new URL(page.url()).hash;
  const address = () => new URLSearchParams(hash().split("?")[1]).get("a");
  const pane = (at) => page.locator(`.pane[data-at="${at}"][data-tab="note"]`);
  const row = (at, i) => pane(at).locator(`.ask[data-answer="${i}"]`);
  const question = (i) => row(source.id, i).locator(".ask__q");
  const opened = (at, i) => row(at, i).locator(".ask__q[aria-expanded=true]");
  const expected = "abstract-2~1";
  await page.goto(`${SITE}#/${source.id}`, { waitUntil: "domcontentloaded" });
  if (await question(0).getAttribute("aria-expanded") !== "true") await question(0).click();
  if (await question(1).getAttribute("aria-expanded") === "true") await question(1).click();
  await question(1).click();
  await opened(source.id, 1).waitFor();
  await opened(source.id, 0).waitFor();
  if (address() !== expected) throw Error(`follow-up answer missing from ${hash()}`);

  const targetAt = target("1.1.1-4", version);
  const symbol = row(source.id, 1).locator(`.ask__a .rd-def[href="#/${targetAt}"]`);
  await symbol.evaluate(async (link) => {
    await new Promise(requestAnimationFrame);
    link.scrollIntoView({ block: "center", inline: "nearest", behavior: "instant" });
  });
  const state = () => pane(source.id).locator(".pane__body").evaluate(async (body) => {
    await new Promise((done) => requestAnimationFrame(() => requestAnimationFrame(done)));
    return { top: body.scrollTop, y: window.scrollY, open: [...body.querySelectorAll(".ask[data-open]")].map((el) => el.dataset.answer).join() };
  });
  const before = await state();
  if (before.top < 1) throw Error("symbol journey did not start with a scrolled pane");
  await symbol.click();
  await pane(targetAt).waitFor();
  if (address()) throw Error("the symbol destination inherited the source answer");
  await page.goBack();
  await opened(source.id, 1).waitFor();
  const back = await state();
  if (address() !== expected || back.open !== before.open) throw Error("Back from the symbol lost the selected answer or changed which answers are open");
  if (Math.abs(back.top - before.top) > 2 || Math.abs(back.y - before.y) > 2) {
    throw Error(`Back from the symbol: pane ${before.top}→${back.top}, article ${before.y}→${back.y}`);
  }
  await page.goForward();
  await pane(targetAt).waitFor();
  await page.goBack();
  await opened(source.id, 1).waitFor();

  await page.locator("#tab-lean").click();
  if (address() !== expected) throw Error("switching tabs lost the answer");
  await page.locator("#tab-note").click();
  await opened(source.id, 1).waitFor();
  await page.reload({ waitUntil: "domcontentloaded" });
  await opened(source.id, 1).waitFor();
  const inView = () => page.waitForFunction((at) => {
    const row = document.querySelector(`.pane[data-at="${at}"] .ask[data-answer="1"]`);
    const question = row?.querySelector(".ask__q")?.getBoundingClientRect();
    const body = row?.closest(".pane__body")?.getBoundingClientRect();
    return question && body && question.bottom > body.top && question.top < body.bottom;
  }, source.id);
  await inView();

  // Reopening an answer by URL in the same tab is a new visit, even if the
  // reader just followed a definition from much lower down in the same note.
  const direct = page.url();
  const elsewhere = pane(source.id).locator(".note__symbols a").last();
  const destination = (await elsewhere.getAttribute("href")).slice(2);
  if (destination === source.id) throw Error("definition must leave the abstract");
  await elsewhere.click();
  await pane(destination).waitFor();
  await page.goto(direct);
  await opened(source.id, 1).waitFor();
  await inView().catch(() => { throw Error("a new visit to an answer reused an old scroll position"); });

  if (!mobile) {
    const other = version === "original" ? "funnel" : "original";
    await page.locator(`.versions__one[data-v="${other}"]`).click();
    await opened(target("abstract-2", other), 1).waitFor();
    if (address() !== expected) throw Error("switching editions lost the answer");
  }
}

async function check(browser, version, mobile) {
  let rows = passages(version);
  const editionSize = rows.length;
  if (ids.length) rows = rows.filter((p) => ids.includes(p.id) || ids.includes(p.own));
  else if (mobile) rows = phone(rows);
  if (!rows.length) return;
  const view = mobile ? { width: 390, height: 844 } : { width: 1440, height: 860 };
  const name = `${version} ${view.width}px`, totals = {};
  const page = await browser.newPage({ viewport: view, hasTouch: mobile, isMobile: mobile, reducedMotion: "reduce" });
  page.setDefaultTimeout(8000);
  const fail = (s) => { const line = `${name} ${s}`; if (seen.has(line)) return; seen.add(line); faults.push(line); console.error(line); };
  page.on("pageerror", (e) => fail(e.message));
  page.on("console", (m) => { if (m.type() === "error") fail(m.text().slice(0, 240)); });
  try {
    await page.goto(`${SITE}#/${rows[0].id}`, { waitUntil: "domcontentloaded" });
    await page.waitForSelector(`.paper[data-v="${version}"]:not([data-later])`, { timeout: 30_000 });
    await page.evaluate(() => document.fonts.ready.then(() => true));
    for (let i = 0; i < rows.length; i += 25) {
      const result = await page.evaluate(examine, rows.slice(i, i + 25));
      result.problems.forEach(fail);
      for (const [key, n] of Object.entries(result.totals)) totals[key] = (totals[key] ?? 0) + n;
      if (i % 100 === 75 || i + 25 >= rows.length) console.log(name, totals);
    }
    await journeys(page, version, rows, mobile).catch((e) => fail(`navigation ${e.message.slice(0, 500)}`));
    await shareComparison(page, rows).catch((e) => fail(`shared comparison ${e.message.slice(0, 500)}`));
    await shareAnswer(page, version, rows, mobile).catch((e) => fail(`shared answer ${e.message.slice(0, 500)}`));
    if (rows.length === editionSize) {
      if (!totals.answerLinks) fail("no symbol links in follow-up answers");
      if (!totals.leanLinks) fail("no symbol links in Lean comparisons");
    }
    if (totals.passages !== rows.length) fail(`checked ${totals.passages} of ${rows.length} passages`);
  } finally { await page.close(); }
}
// Resolve every declaration against the files actually served, including the code above
// the declaration. Several different points may reuse a declaration in different ways.
const files = new Map();
for (const row of Object.values(records)) for (const item of row.lean) {
  const [path, line] = item.to.split("#");
  if (!path.startsWith("data/lean/") || !/^L\d+$/.test(line)) throw Error(`Not a local Lean declaration: ${item.to}`);
  if (!files.has(path)) {
    const response = await fetch(new URL(path, SITE));
    if (!response.ok) throw Error(`${response.status} ${path}`);
    files.set(path, new Map([...((await response.text()).matchAll(/<span id="(L\d+)">([^<]*)<\/span>/g))].map((m) => [m[1], m[2]])));
  }
  if (!files.get(path).get(line)?.includes(item.name.split(".").at(-1).replaceAll("'", "&#x27;"))) throw Error(`Missing ${item.name} at ${item.to}`);
}
console.log(`Checked ${files.size} local Lean files`);
const browser = await open();
try {
  for (const mobile of [false, true]) for (const version of ["funnel", "original"]) await check(browser, version, mobile);
} finally { await browser.close(); }
if (!seen.size && ids.length && !ids.some((id) => records[id] || original[id])) throw Error("Unknown passage");
if (faults.length) throw Error(`${faults.length} passage checks failed`);
