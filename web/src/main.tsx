import { Component, StrictMode, type ReactNode } from "react";
import { createRoot } from "react-dom/client";
import "@fontsource/stix-two-text/400.css";
import "@fontsource/stix-two-text/400-italic.css";
import "@fontsource/stix-two-text/500.css";
import "@fontsource/stix-two-text/600.css";
import "@fontsource/stix-two-text/600-italic.css";
import "@fontsource-variable/source-sans-3/wght.css";
import "@fontsource-variable/source-sans-3/wght-italic.css";
import "katex/dist/katex.min.css";
import "./math.css";
import "./styles/tokens.css";
import "./styles/topics.css";
import "./styles/base.css";
import "./styles/app.css";
import "./styles/figures.css";
import "./read/read.css";
import "./read/tip.css";
import { App } from "./App";
import { READ } from "./copy";
import { current } from "./place";
import { paper } from "./read/paper";

void paper(current().v ?? "funnel").catch(() => undefined);
/** After an error React takes the whole page away. This says so and leads to the PDF. */
class Guard extends Component<{ children: ReactNode }, { stopped: boolean }> {
  state = { stopped: false };
  static getDerivedStateFromError() { return { stopped: true }; }
  render() {
    if (!this.state.stopped) return this.props.children;
    return <p className="app-state" role="alert">{READ.stopped} <a href="" onClick={(e) => { e.preventDefault(); window.location.reload(); }}>{READ.reload}</a> {READ.instead} <a href={`${import.meta.env.BASE_URL}funnel.pdf`}>{READ.stoppedPdf}</a>.</p>;
  }
}
createRoot(document.getElementById("root")!).render(<StrictMode><Guard><App /></Guard></StrictMode>);
