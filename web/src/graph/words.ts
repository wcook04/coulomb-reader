// The words of the Graph tab.
const list = (names: string[]) => (names.length < 2 ? names.join("") : `${names.slice(0, -1).join(", ")} and ${names.at(-1)}`);
export const GRAPH = {
  views: "What the graph shows", one: "This passage", all: "Whole proof", none: "This passage has no dependencies on the map.",
  uses: "Uses", used: "Used by", cited: "Named in the text", uncited: "Used, but not named there",
  line: "From a statement to one that uses it, directly or through statements not shown here. A use has no line of its own where a chain of lines already joins the two.",
  /** A statement from which no use leads to the drawing, nor back. */
  apart: (name: string, nearest: boolean) => `${nearest ? `The nearest statement in the text is ${name}. ` : ""}None of the statements shown here uses ${nearest ? "it" : name}.`,
  /** `names` runs from the statement in hand to the one that is marked. */
  place(names: string[], way: "on" | "usedFor" | "uses" | "related", nearest: boolean): string {
    const [first, last, between] = [names[0], names.at(-1)!, names.slice(1, -1)], found = `The nearest statement in the text is ${first}`;
    if (way === "on") return `${found}, which is marked.`;
    const verb = way === "related" ? "is linked to" : way === "usedFor" ? "is used for" : "uses", said = between.length ? `${verb} ${last} through ${list(between)}. ${last} is marked.` : `${verb} ${last}, which is marked.`;
    return nearest ? `${found}. It ${said}` : `${first} ${said}`;
  },
};
