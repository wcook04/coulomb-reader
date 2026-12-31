// What the passages are about. Each has one topic, given in content/notes. The colours are in styles/topics.css, written by
// scripts/topic-colours.ts.
export type TopicId = "strands" | "space" | "disks" | "floer" | "counts" | "gradings" | "mirror";
export const TOPICS: { id: TopicId; name: string }[] = [
  { id: "strands", name: "KLRW category" },
  { id: "space", name: "Coulomb branch" },
  { id: "disks", name: "Cylindrical model" },
  { id: "floer", name: "Wrapped Floer theory" },
  { id: "counts", name: "Disk counts" },
  { id: "gradings", name: "Gradings" },
  { id: "mirror", name: "Mirror symmetry" },
];
export const topicName = (id: TopicId): string => TOPICS.find((t) => t.id === id)!.name;
