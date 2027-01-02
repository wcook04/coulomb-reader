// The moving picture or the model of a passage, by its scene.
import type { Scene } from "../types";
import { Strands } from "../strands/Strands";
import { Cover } from "./cover/Cover";
import { Pentagon } from "./pentagon/Pentagon";
import { Solid } from "./solid/Solid";
import { Wrap } from "./wrap/Wrap";

export function Model({ scene }: { scene: Scene }) {
  switch (scene) {
    case "cover": return <Cover scene={scene} />;
    case "pentagon": return <Pentagon scene={scene} />;
    case "faces": case "surfaces": return <Solid scene={scene} />;
    case "turns": case "points": return <Wrap scene={scene} />;
    default: return <Strands scene={scene} />;
  }
}
