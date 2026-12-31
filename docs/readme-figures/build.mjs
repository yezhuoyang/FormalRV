// Renders the figures of the root README from formalrv.org into this folder:
//   pipeline.gif   src/pipeline.html, one frame per layer
//   design.png     the home page's diagram of the four languages
//   results.png    the overview of the Gap page
//   view-*.png, proof.gif   live views of the documentation (or of a build of it, DOCS=<address>)
// Needs Node 22 or later, Chrome (or CHROME=<path>) and ffmpeg.
// Run: node docs/readme-figures/build.mjs [pipeline|design|results|views]
import { spawn, execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const site = "https://formalrv.org",
  docs = process.env.DOCS ?? "https://yezhuoyang.github.io/FormalRV",
  here = import.meta.dirname,
  only = process.argv[2];
const work = fs.mkdtempSync(path.join(os.tmpdir(), "readme-figures-"));
const chromePath =
  process.env.CHROME ??
  {
    win32: "C:/Program Files/Google/Chrome/Application/chrome.exe",
    darwin: "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
  }[process.platform] ??
  "google-chrome";
const profile = path.join(work, "profile");
const chrome = spawn(
  chromePath,
  [
    "--headless=new",
    "--hide-scrollbars",
    "--no-first-run",
    "--remote-debugging-port=0",
    `--user-data-dir=${profile}`,
    "about:blank",
  ],
  { stdio: "ignore" },
);
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
async function until(what, read) {
  for (let i = 0; i < 150; i++) {
    const value = await read();
    if (value) return value;
    await sleep(200);
  }
  throw new Error(`Timed out: ${what}`);
}

const port = await until("Chrome", () => {
  try {
    return fs.readFileSync(path.join(profile, "DevToolsActivePort"), "utf8").split("\n")[0];
  } catch {
    return null;
  }
});
const target = await until("a page", async () =>
  (await (await fetch(`http://127.0.0.1:${port}/json`)).json()).find((t) => t.type === "page"),
);
const socket = new WebSocket(target.webSocketDebuggerUrl);
await new Promise((resolve) => {
  socket.onopen = resolve;
});
let last = 0;
const waiting = new Map();
socket.onmessage = (event) => {
  const message = JSON.parse(event.data);
  if (message.id) waiting.get(message.id)(message);
};
const send = (method, params = {}) =>
  new Promise((resolve, reject) => {
    waiting.set(++last, (m) =>
      m.error ? reject(new Error(`${method}: ${m.error.message}`)) : resolve(m.result),
    );
    socket.send(JSON.stringify({ id: last, method, params }));
  });
async function run(expression) {
  const r = await send("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true });
  if (r.exceptionDetails)
    throw new Error(r.exceptionDetails.exception?.description ?? r.exceptionDetails.text);
  return r.result.value;
}
async function open(url, width, ready, height = 900) {
  await send("Emulation.setDeviceMetricsOverride", {
    width,
    height,
    deviceScaleFactor: 2,
    mobile: false,
  });
  await send("Page.navigate", { url: new URL(url, site).href });
  await until(url, () => run(ready).catch(() => false));
  await run("document.fonts.ready.then(()=>true)");
}
// The part of the page that holds the elements `selector` names, with a margin.
async function picture(selector, file, margin = 0) {
  const box =
    await run(`(()=>{const r=[...document.querySelectorAll(${JSON.stringify(selector)})].map(e=>e.getBoundingClientRect());
  if(!r.length)throw new Error('Nothing matches');
  const x=Math.min(...r.map(b=>b.left))+scrollX,y=Math.min(...r.map(b=>b.top))+scrollY;
  return {x,y,width:Math.max(...r.map(b=>b.right))+scrollX-x,height:Math.max(...r.map(b=>b.bottom))+scrollY-y};})()`);
  const clip = {
    x: box.x - margin,
    y: box.y - margin,
    width: box.width + 2 * margin,
    height: box.height + 2 * margin,
    scale: 1,
  };
  const { data } = await send("Page.captureScreenshot", {
    format: "png",
    captureBeyondViewport: true,
    clip,
  });
  fs.writeFileSync(file, Buffer.from(data, "base64"));
}
// What the window shows.
async function shown(file) {
  await sleep(400);
  const { data } = await send("Page.captureScreenshot", { format: "png" });
  fs.writeFileSync(file, Buffer.from(data, "base64"));
}
const press = (words, times = 1) =>
  run(`(()=>{const b=[...document.querySelectorAll('button')].find(b=>[b.textContent.trim(),b.title,b.ariaLabel].includes(${JSON.stringify(words)}));
 if(!b)throw new Error('No button '+${JSON.stringify(words)});
 for(let i=0;i<${times};i++)b.click();return true;})()`);
// Frames, each shown for some seconds, as one animation.
function animation(frames, width, colors, to) {
  const list = frames.map(([file, hold]) => `file '${path.basename(file)}'\nduration ${hold}`);
  fs.writeFileSync(
    path.join(work, "frames.txt"),
    `${list.join("\n")}\nfile '${path.basename(frames.at(-1)[0])}'\n`,
  );
  ffmpeg(
    "-f",
    "concat",
    "-i",
    path.join(work, "frames.txt"),
    "-vf",
    `scale=${width}:-1:flags=lanczos,split[a][b];[a]palettegen=max_colors=${colors}:stats_mode=full[p];[b][p]paletteuse=dither=none:diff_mode=rectangle`,
    "-fps_mode",
    "vfr",
    "-loop",
    "0",
    to,
  );
}
const ffmpeg = (...args) =>
  execFileSync("ffmpeg", ["-loglevel", "error", "-y", ...args], { stdio: "inherit" });
const style = (css) =>
  run(
    `(()=>{const s=document.createElement('style');s.textContent=${JSON.stringify(css)};document.head.append(s);return true;})()`,
  );
const small = (from, to) =>
  ffmpeg(
    "-i",
    from,
    "-vf",
    "split[a][b];[a]palettegen=max_colors=256[p];[b][p]paletteuse=dither=none",
    to,
  );

const figures = {
  async pipeline() {
    await open("/robots.txt", 1000, 'document.readyState==="complete"');
    const { frameTree } = await send("Page.getFrameTree");
    await send("Page.setDocumentContent", {
      frameId: frameTree.frame.id,
      html: fs.readFileSync(path.join(here, "src/pipeline.html"), "utf8"),
    });
    await until("src/pipeline.html", () => run("window.ready===true"));
    const seconds = [4, 4, 5, 5, 5],
      frames = [];
    for (const [n, hold] of seconds.entries()) {
      await run(`show(${n});document.fonts.ready.then(()=>true)`);
      await sleep(300);
      await picture("#frame", path.join(work, `${n}.png`));
      frames.push([path.join(work, `${n}.png`), hold]);
    }
    animation(frames, 1760, 200, path.join(here, "pipeline.gif"));
  },
  async design() {
    await open("/", 1080, '!!document.querySelector(".audit-flow")');
    await style(".site-header,.agent-launch{display:none!important}");
    await picture(".audit-flow", path.join(work, "design.png"), 14);
    small(path.join(work, "design.png"), path.join(here, "design.png"));
  },
  async results() {
    await open("/gap/", 1140, 'document.querySelectorAll("#overview-chart svg text").length>20');
    await style(".site-header,.agent-launch{display:none!important}");
    // An exponent of five digits is written without the thousands space, which reads as a second number.
    await run(
      `(()=>{for(const t of document.querySelectorAll('#overview-chart text'))if(!t.children.length)t.textContent=t.textContent.replace(/(?<=[⁰¹²³⁴-⁹])\\s(?=[⁰¹²³⁴-⁹])/gu,'');return true;})()`,
    );
    await picture(".gp-legend,#overview-chart", path.join(work, "results.png"), 12);
    small(path.join(work, "results.png"), path.join(here, "results.png"));
  },
  async views() {
    const view = (page, height) =>
      open(`${docs}/_live/${page}.html`, 900, 'document.querySelectorAll("svg").length>0', height);
    const still = async (name) => {
      await shown(path.join(work, `${name}.png`));
      small(path.join(work, `${name}.png`), path.join(here, `view-${name}.png`));
    };
    await view("start-views-9", 600);
    await press("Diagram");
    await still("layers");
    await view("start-views-5", 600);
    await press("›", 9);
    await still("compile");
    await view("start-views-7", 600);
    await press("›", 2);
    await still("noise");
    await view("guide-proofs-1", 800);
    const frames = [],
      step = async (words, hold) => {
        // From the first step on the circuit stays at the top and the steps below it stand still.
        if (words) {
          await press(words);
          await run(
            '(()=>{const e=document.querySelector(".pf-program");e.style.position="static";scrollTo(0,e.getBoundingClientRect().top+scrollY-8);return true;})()',
          );
        }
        frames.push([path.join(work, `proof${frames.length}.png`), hold]);
        await shown(frames.at(-1)[0]);
      };
    await step(null, 3);
    for (const hold of [2.5, 2.5, 2.5, 2.5, 3]) await step("›", hold);
    await step("Dirac notation", 4);
    for (const hold of [2, 2, 3]) await step("‹", hold);
    animation(frames, 1300, 128, path.join(here, "proof.gif"));
  },
};
try {
  await send("Page.enable");
  for (const [name, draw] of Object.entries(figures))
    if (!only || only === name) {
      await draw();
      console.log(name);
    }
} finally {
  socket.close();
  chrome.kill();
  await sleep(500);
  fs.rmSync(work, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
}
