declare module "virtual:drawings" { const all: Record<string, { file: string; w: number; h: number; alt?: string; live?: true }>; export default all; }
declare module "virtual:live" { const all: Record<string, import("./read/live").Live>; export default all; }
