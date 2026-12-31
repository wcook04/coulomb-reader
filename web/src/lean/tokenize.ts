// Lean 4 source as coloured pieces, for reading. It does not parse, and the pieces joined together are always the source. Ported from the
// Navier-Stokes reader. New here: nested brackets in attributes, operators that end in a small letter (→ₗ, *ᵥ, ≃ₘ), numerals and strings
// in all forms, the name that is declared, and the local names wherever they are used.
export type Kind = "space" | "comment" | "string" | "attr" | "keyword" | "decl" | "local" | "number" | "op" | "bracket" | "type" | "name";
export interface Token { kind: Kind; text: string; /** Of a bracket: how many are open round it. */ depth?: number }

const words = (s: string) => new Set(s.split(" "));
const DECLARES = words("theorem lemma def abbrev structure class inductive opaque axiom instance");
const KEYWORDS = words(
  "theorem lemma def abbrev structure class instance inductive coinductive example axiom opaque namespace section end open variable universe import " +
  "noncomputable private protected public meta partial unsafe nonrec extends where with deriving export fun λ let let_fun in if then else match do return for unless mut " +
  "Type Prop Sort mutual macro macro_rules syntax notation notation3 infix infixl infixr prefix postfix elab elab_rules initialize local scoped attribute set_option omit include " +
  "using at from termination_by decreasing_by sorry haveI letI forall",
);
/** Words that are always tactics or steps of a proof in this library. */
const TACTICS = words(
  "by have show suffices calc obtain rcases rintro intro intros apply exact refine refine' simp simpa simp_all simp_rw dsimp simp? simpa? rw rwa erw nth_rewrite nth_rw " +
  "filter_upwards linarith nlinarith norm_num norm_cast push_cast positivity gcongr field_simp ring_nf linear_combination omega decide aesop aesop_cat tauto grind contradiction " +
  "exfalso by_contra by_contra! by_cases rfl all_goals any_goals try repeat first constructor unfold change convert convert_to specialize rename_i lift fun_prop measurability " +
  "continuity exact_mod_cast assumption assumption_mod_cast trivial nofun nomatch infer_instance classical funext congrm subst induction induction' cases cases' rcases' bound_tac peel " +
  "choose wlog next swap pick_goal absurd push_neg contrapose contrapose! ext1 apply_fun slice_lhs slice_rhs conv conv_lhs conv_rhs replace",
);
/** Tactics whose words are names as well: coloured only where a tactic can start. */
const POSITIONAL = words("left right use ext ring field congr bound set rel abel exacts symm trans module noncomm_ring clear revert generalize infer_param refold_let delta");
const LEAD = words("by · ; <;> ( | then else => ↦ try repeat all_goals any_goals first");
const QUANTIFIERS = words("∀ ∃ ∃! fun λ ∀ᵐ ∃ᵐ ∀ᶠ ∃ᶠ ∫ ∫⁻ ∮ ⨍ ∑ ∏ ∐ ⨆ ⨅ ⋃ ⋂ Σ Π Σ' ∑' ∏' ⨁ ⨂ forall");
const NAMED_NEXT = words("have haveI let letI let_fun set suffices obtain by_contra by_contra! by_cases replace choose generalize");
const NAMED_TO_END = words("intro intros rintro ext funext rename_i with choose");

const OPEN = new Set("({[⦃⟨⟮⟪"), CLOSE = new Set(")}]⦄⟩⟯⟫");
const SPACE = /\s+/y;
const NUMBER = /0[xX][\da-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?/y;
const STRING = /r(#+)"[\s\S]*?"\1|r"[^"]*"|(?:[sfm]!)?"(?:[^"\\]|\\[\s\S])*"?/y;
const CHAR = /'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^'\\\n])'/uy;
const COMMAND = /#[a-z_]+/y;
// Small letters that stand below or above the line belong to the operator before them, and so do the letters of →L[ and →SL[.
const SMALL = "[\\u2070-\\u209c\\u1d2c-\\u1d6a\\u1d9c-\\u1dbf\\u2c7c\\u02b0-\\u02b8\\u02e1-\\u02e3]";
const OPERATOR = new RegExp(`:=|=>|->|<->|<-|<;>|<\\|>|\\|>\\.?|<\\||\\.\\.[.<]?|::|&&|\\|\\||!=|==|∃!|[∑∏Σ]'|⁻¹'?|''|⁻[⁰¹²³⁴-⁹ᵐᵀ]|[ᶜᵒᵈᵃᵐⁿᵖᵀᴴˣˢᗮ⁰-⁹]+|[→≃↪↠≅⟶≌](?:[A-Z]{1,3}(?=\\[)|${SMALL}|[*+⋆ₗᵢ])*|[∘*•⬝=≤<∀∃∫⊗×⊕∩∪+≡≈]${SMALL}+`, "uy");
const SEGMENT = "(?:«[^»\\n]*»|[\\p{L}_][\\p{L}\\p{N}\\p{M}_'!?]*)";
const IDENT = new RegExp(`\\.?${SEGMENT}(?:\\.(?:«[^»\\n]*»|[\\p{L}\\p{N}_][\\p{L}\\p{N}\\p{M}_'!?]*))*`, "uy");

const match = (re: RegExp, source: string, at: number): string | undefined => { re.lastIndex = at; return re.exec(source)?.[0] || undefined; };
/** The place just after the block comment that opens at `at`. Comments stand inside comments. */
function blockEnd(source: string, at: number): number {
  let depth = 0, i = at;
  while (i < source.length) {
    if (source.startsWith("/-", i)) { depth++; i += 2; }
    else if (source.startsWith("-/", i)) { i += 2; if (--depth === 0) return i; }
    else i++;
  }
  return source.length;
}
/** The pieces of the attributes `@[...]` that open at `at`. Brackets, strings and comments may stand in them. */
function attributes(source: string, at: number): Token[] {
  const out: Token[] = []; let depth = 0, i = at + 1, from = at;
  const upTo = (end: number, kind: Kind, next: number) => { if (end > from) out.push({ kind: "attr", text: source.slice(from, end) }); if (next > end) out.push({ kind, text: source.slice(end, next) }); from = i = next; };
  while (i < source.length) {
    if (source.startsWith("/-", i)) upTo(i, "comment", blockEnd(source, i));
    else if (source[i] === '"') upTo(i, "string", i + match(STRING, source, i)!.length);
    else { if (source[i] === "[") depth++; else if (source[i] === "]" && --depth === 0) { i++; break; } i++; }
  }
  upTo(i, "attr", i);
  return out;
}
/** A letter that stands for a set or a space (ℝ, ℂ, 𝕜) and a name with a capital are coloured as types. */
const kindOf = (name: string): Kind => (/^\p{Lu}/u.test(name.slice(name.lastIndexOf(".") + 1)) ? "type" : "name");

export function tokenize(source: string): Token[] {
  const out: Token[] = []; let i = 0, fresh = true, prev: Token | undefined;
  const emit = (kind: Kind, text: string) => {
    const t: Token = { kind, text };
    out.push(t); i += text.length;
    if (kind !== "comment") { prev = t; fresh = false; }
  };
  while (i < source.length) {
    const c = source[i], space = match(SPACE, source, i);
    if (space) { out.push({ kind: "space", text: space }); i += space.length; if (space.includes("\n")) fresh = true; continue; }
    if (source.startsWith("/-", i)) { emit("comment", source.slice(i, blockEnd(source, i))); continue; }
    if (source.startsWith("--", i)) { const end = source.indexOf("\n", i); emit("comment", source.slice(i, end < 0 ? source.length : end)); continue; }
    if (source.startsWith("@[", i)) { for (const t of attributes(source, i)) emit(t.kind, t.text); fresh = true; continue; }
    const literal = match(STRING, source, i) ?? (c === "'" ? match(CHAR, source, i) : undefined);
    if (literal) { emit("string", literal); continue; }
    const command = c === "#" && match(COMMAND, source, i);
    if (command) { emit("keyword", command); continue; }
    if (OPEN.has(c) || CLOSE.has(c)) { emit("bracket", c); continue; }
    const op = match(OPERATOR, source, i);
    if (op) { emit(QUANTIFIERS.has(op) ? "keyword" : "op", op); continue; }
    const number = c >= "0" && c <= "9" && match(NUMBER, source, i);
    if (number) { emit("number", number); continue; }
    const name = match(IDENT, source, i);
    if (name) {
      const field = /^[^\S\n]*:(?!=)/.test(source.slice(i + name.length, i + name.length + 40)), before = prev as Token | undefined;
      if (KEYWORDS.has(name) || QUANTIFIERS.has(name)) emit("keyword", name);
      else if (TACTICS.has(name) && !field) emit("keyword", name);
      else if (name === "only" && before?.kind === "keyword") emit("keyword", name);
      else if (POSITIONAL.has(name) && !field && (fresh || (before && LEAD.has(before.text)))) emit("keyword", name);
      else emit(kindOf(name), name);
      continue;
    }
    const one = String.fromCodePoint(source.codePointAt(i)!);
    emit(QUANTIFIERS.has(one) ? "keyword" : "op", one);
  }
  return nest(locals(out));
}

const isName = (t?: Token) => t?.kind === "name" || t?.kind === "type";
function closeOf(real: Token[], open: number): number {
  let depth = 0;
  for (let j = open; j < real.length; j++) if (real[j].kind === "bracket") { if (OPEN.has(real[j].text)) depth++; else if (--depth === 0) return j; }
  return real.length - 1;
}
/** Colours the name that is declared, and each local name where it is bound and wherever it is used after that. */
function locals(tokens: Token[]): Token[] {
  const real: Token[] = [], line: number[] = []; let n = 0;
  for (const t of tokens) {
    if (t.kind === "space") n += t.text.split("\n").length - 1;
    else if (t.kind !== "comment" && t.kind !== "attr") { real.push(t); line.push(n); }
  }
  const bind = (t: Token) => { if (!t.text.includes(".")) t.kind = "local"; };
  /** The names in `(a b : T)`. */
  const group = (open: number) => {
    let j = open + 1;
    while (isName(real[j]) || real[j]?.text === "_") j++;
    if (real[j]?.text === ":") for (const t of real.slice(open + 1, j)) if (isName(t)) bind(t);
  };
  /** The names in a pattern such as `⟨x, hx⟩`. */
  const pattern = (open: number) => { const end = closeOf(real, open); for (let j = open + 1; j < end; j++) if (isName(real[j])) bind(real[j]); return end + 1; };

  // `variable (r : ℕ) in` before a declaration
  if (real[0]?.text === "variable") for (let j = 1; j < real.length && real[j].text !== "in"; j++) if (real[j].kind === "bracket" && OPEN.has(real[j].text)) { group(j); j = closeOf(real, j); }
  const at = real.findIndex((t) => t.kind === "keyword" && DECLARES.has(t.text)), what = real[at]?.text;
  if (at >= 0) {
    // `class inductive` and `instance (priority := 100) name`
    let j = at + 1;
    if (real[j]?.kind === "keyword") j++;
    if (real[j]?.text === "(" && what === "instance") j = closeOf(real, j) + 1;
    if (isName(real[j])) real[j].kind = "decl";
    // The binders of the declaration end at its colon. In a structure every field has its own.
    const all = what === "structure" || what === "class" || what === "inductive";
    for (; j < real.length; j++) {
      if (!all && [":=", ":", "where", "by"].includes(real[j].text)) break;
      if (real[j].kind === "bracket" && OPEN.has(real[j].text)) { group(j); if (!all) j = closeOf(real, j); }
    }
  }
  real.forEach((t, i) => {
    if (QUANTIFIERS.has(t.text)) {
      for (let j = i + 1; ; ) {
        const u = real[j];
        if (isName(u)) { bind(u); j++; }
        else if (u?.text === "⟨") j = pattern(j);
        else if (u?.kind === "bracket" && OPEN.has(u.text) && u.text !== "[") { group(j); j = closeOf(real, j) + 1; }
        else if (u?.text === "_" || u?.kind === "local") j++;
        else break;
      }
    } else if (t.kind === "keyword") {
      if (NAMED_NEXT.has(t.text)) { if (isName(real[i + 1])) bind(real[i + 1]); else if (real[i + 1]?.text === "⟨") pattern(i + 1); }
      if (NAMED_TO_END.has(t.text)) for (let j = i + 1; j < real.length && line[j] === line[i]; j++) {
        const u = real[j];
        if (isName(u)) bind(u);
        else if (u.kind !== "bracket" && u.kind !== "local" && ![",", "|", "_", "-"].includes(u.text) && u.text !== "rfl") break;
      }
    }
  });
  const known = new Set(tokens.filter((t) => t.kind === "local").map((t) => t.text));
  // `hf.isOpen` is the local name `hf` and then a name of the library.
  return tokens.flatMap((t) => {
    if (!isName(t) || t.text.startsWith(".")) return [t];
    const dot = t.text.indexOf("."), head = dot < 0 ? t.text : t.text.slice(0, dot);
    // One letter before the full stop, as in `σ.IsNondegenerate`, is a variable of the file, which the piece of code does not show.
    if (!known.has(head) && !(dot > 0 && /^\p{L}[\p{No}\p{Lm}']*$/u.test(head))) return [t];
    return dot < 0 ? [{ kind: "local" as const, text: head }] : [{ kind: "local" as const, text: head }, { kind: kindOf(t.text), text: t.text.slice(dot) }];
  });
}
/** Counts the brackets that are open, for their colours. */
function nest(tokens: Token[]): Token[] {
  let depth = 0;
  for (const t of tokens) if (t.kind === "bracket") t.depth = OPEN.has(t.text) ? depth++ : (depth = Math.max(0, depth - 1));
  return tokens;
}

/** The tokens of each line of the source. The spaces at the start of a line are its `indent` and stay in the first token. */
export interface Line { indent: number; tokens: Token[] }
export function linesOf(tokens: Token[]): Line[] {
  const rows: Token[][] = [[]];
  for (const t of tokens) t.text.split("\n").forEach((text, k) => { if (k) rows.push([]); if (text) rows.at(-1)!.push({ ...t, text }); });
  return rows.map((row) => ({ indent: /^ */.exec(row.map((t) => t.text).join(""))![0].length, tokens: row }));
}
