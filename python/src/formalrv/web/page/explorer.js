// The live Explorer: edit a program of any layer, compile it in the Python session behind the page, and
// step through what the compiler did.
import { layerInfo, layerOrder, stepsOf } from "/explore/trace-model.js";
import {
  createEditor,
  inline,
  renderDiagnostics,
  renderMachineForm,
  renderProgram,
  renderResult,
  renderStepper,
  renderSymbols,
  stepKeyForLayer,
} from "/explore/workbench.js";
import { escapeHTML } from "./html.js";

const SHELL = `<main class="xp" id="workbench">
<section class="pane pane-source">
 <header class="pane-head"><h1 class="pane-title">Source</h1><div class="segment" id="layers" role="group" aria-label="Layer"></div><select id="examples" aria-label="Example"></select><span class="pane-state" id="state"></span></header>
 <div class="source-strip"><p class="xp-blurb" id="about"></p><div class="symbols" id="symbols"></div></div>
 <div class="editor" id="editor"></div>
 <div class="diagnostics" id="diagnostics" hidden></div>
</section>
<div class="splitter" id="splitter" role="separator" aria-orientation="vertical" aria-label="Resize the panes" title="Drag to resize"></div>
<section class="pane pane-output">
 <header class="pane-head"><h2 class="pane-title">Compiler</h2><label class="field" id="machine-field"><select id="machines" aria-label="Machine"></select></label><button type="button" class="button small" id="machine-open">Machine…</button>
 <label class="field"><input id="inputs" class="text-input" autocomplete="off" spellcheck="false" placeholder="n=3 a=5" title="Values of the program's parameters"></label>
 <div class="xp-actions"><button class="button primary small" id="compile" type="button" title="Ctrl+Enter">Compile</button></div></header>
 <div class="stepper" id="stepper"></div>
 <div class="adopt-row" id="adopt-row" hidden><button class="text-button" id="adopt" type="button"></button></div>
</section>
<section class="dock" id="dock"><div class="result" id="result"></div><button type="button" class="dock-toggle" id="details" aria-expanded="false" hidden>Details</button></section>
</main>
<dialog id="machine-dialog" class="xp-dialog"><div class="dialog-top"><h2>Machine parameters</h2><button type="button" class="icon-button close-dialog" aria-label="Close">×</button></div><p class="block-note" id="machine-about"></p><div id="machine-form"></div></dialog>`;

// The Python session: the local server that sent this page, or the notebook widget around it.
function session() {
  if (location.protocol === "http:")
    return (request) =>
      fetch(location.href, { method: "POST", body: JSON.stringify(request) }).then((reply) =>
        reply.json(),
      );
  const waiting = new Map();
  let last = 0;
  addEventListener("message", (event) => {
    if (event.source !== parent || !waiting.has(event.data?.id)) return;
    waiting.get(event.data.id)(event.data.reply);
    waiting.delete(event.data.id);
  });
  return (request) =>
    new Promise((resolve) => {
      waiting.set(++last, resolve);
      parent.postMessage({ id: last, request }, "*");
    });
}

const sameLines = (text) =>
  text
    .split(/[\s,;]+/)
    .filter(Boolean)
    .join("\n") + (text.trim() ? "\n" : "");
const options = (items, current) =>
  items
    .map(
      ({ id, title }) =>
        `<option value="${id}"${id === current ? " selected" : ""}>${escapeHTML(title)}</option>`,
    )
    .join("");

export function main(root, { examples, machines, start }) {
  root.classList.add("xp-app");
  root.insertAdjacentHTML("beforeend", SHELL);
  const $ = (id) => document.getElementById(id),
    ask = session();
  const view = {
    layer: start.layer,
    machine: start.machine,
    machineId: null,
    example: null,
    trace: null,
    step: "source",
    diff: true,
    mark: null,
    busy: false,
    again: false, // a compile was asked for during another one
    shown: null,
  };
  const presetOf = (text) => machines.find((m) => m.text === text)?.id ?? null;

  const draft = () => ({
    layer: view.layer,
    text: editor.getText(),
    machine: view.layer === "sysprog" ? "" : view.machine,
    inputs: sameLines($("inputs").value),
  });
  const isCompiled = () => {
    const t = view.trace,
      d = draft();
    return (
      Boolean(t) &&
      t.source.layer === d.layer &&
      t.source.text === d.text &&
      t.options.machine === d.machine &&
      t.options.inputs === d.inputs
    );
  };

  function paintControls() {
    $("layers").innerHTML = layerOrder
      .map(
        (l) =>
          `<button type="button" data-layer="${l}" aria-pressed="${l === view.layer}" title="${escapeHTML(layerInfo[l].name)}">${layerInfo[l].ext}</button>`,
      )
      .join("");
    const groups = [...new Set(examples.map((e) => e.group))];
    $("examples").innerHTML =
      (view.example ? "" : '<option value="">Your program</option>') +
      groups
        .map(
          (g) =>
            `<optgroup label="${escapeHTML(g)}">${options(
              examples.filter((e) => e.group === g),
              view.example,
            )}</optgroup>`,
        )
        .join("");
    view.machineId = presetOf(view.machine);
    $("machines").innerHTML =
      (view.machineId
        ? ""
        : `<option value="" selected>${view.machine ? "Your machine" : "No machine"}</option>`) +
      options(machines, view.machineId);
    $("machine-field").hidden = $("machine-open").hidden = view.layer === "sysprog";
    $("machine-about").textContent =
      machines.find((m) => m.id === view.machineId)?.about ??
      "Change a number to try another machine.";
    renderMachineForm($("machine-form"), view.machine, {
      onChange: (text) => {
        view.machine = text;
        paintControls();
        paintState();
        tell();
      },
    });
    $("about").innerHTML = inline(
      examples.find((e) => e.id === view.example)?.about ??
        "Your program. Edit it here, then compile.",
    );
    renderSymbols($("symbols"), view.layer, editor);
  }
  function paintState() {
    const compiled = isCompiled();
    $("compile").disabled = view.busy;
    $("compile").textContent = view.busy ? "Compiling…" : "Compile";
    $("state").textContent = view.busy
      ? "compiling…"
      : compiled
        ? "compiled"
        : view.trace
          ? "edited"
          : "not compiled";
    $("state").dataset.state = compiled ? "live" : "dirty";
  }
  function paintTrace() {
    const { trace } = view;
    $("result").hidden = $("details").hidden = !trace;
    $("adopt-row").hidden = true;
    if (!trace) {
      view.shown = null;
      $("diagnostics").hidden = true;
      view.link = renderProgram($("stepper"), editor.getText(), view.layer, {
        textElsewhere: true,
        note: "Not compiled yet",
        onPick: (line) => editor.reveal(line, { focus: false }),
      });
      return;
    }
    view.shown = renderStepper(
      $("stepper"),
      trace,
      { key: view.step, diff: view.diff },
      {
        markLine: view.mark,
        draft: isCompiled() ? null : { text: editor.getText(), layer: view.layer },
        textElsewhere: true,
        onPick: (line, step) => {
          if (step.kind === "source") editor.reveal(line, { focus: false });
        },
        onSelect: (key) => {
          view.step = key;
          view.mark = null;
          paintTrace();
        },
        onDiff: (value) => {
          view.diff = value;
          paintTrace();
        },
      },
    );
    const step = view.shown.steps[view.shown.index];
    view.step = step.key;
    view.link = step.kind === "source" ? view.shown : null;
    $("adopt-row").hidden = !(step.kind === "output" && step.text != null);
    $("adopt").textContent = `Edit this ${layerInfo[step.layer]?.ext} file as the source`;
    renderDiagnostics($("diagnostics"), trace, {
      onJump: (problem) => {
        if (problem.layer === trace.source.layer && isCompiled()) {
          editor.reveal(problem.line);
          return;
        }
        view.step = stepKeyForLayer(trace, problem.layer);
        view.mark = problem.line;
        paintTrace();
      },
    });
    editor.mark(
      isCompiled() ? trace.diagnostics.filter((d) => d.layer === trace.source.layer && d.line) : [],
    );
    renderResult($("result"), trace);
  }
  function open({ layer, text, machine, inputs, id = null }) {
    Object.assign(view, { layer, example: id, trace: null, step: "source", mark: null });
    if (machine) view.machine = machine;
    editor.setText(text);
    $("inputs").value = (inputs ?? "").split("\n").filter(Boolean).join(" ");
    paintControls();
    paintTrace();
    compile();
  }
  async function compile() {
    view.again = view.busy;
    if (view.busy) return;
    view.busy = true;
    paintState();
    const silent = { missing: "The Python session does not answer. Start the Explorer again." };
    const trace = await ask({ kind: "compile", ...draft() }).catch(() => silent);
    view.busy = false;
    view.mark = null;
    if (view.again) {
      compile();
      return;
    }
    if (trace.missing) {
      paintState();
      $("diagnostics").hidden = false;
      $("diagnostics").textContent = trace.missing;
      return;
    }
    view.trace = trace;
    const steps = stepsOf(trace);
    if (!steps.some((s) => s.key === view.step && (s.text != null || s.kind === "verdict")))
      view.step = "source";
    paintTrace();
    paintState();
  }
  // The session knows the program on the screen, compiled or not.
  const tell = () => ask({ kind: "edit", ...draft() }).catch(() => {});

  let timer = null;
  const editor = createEditor($("editor"), {
    label: "Program source",
    onRun: compile,
    onCursor: (line) => view.link?.light(line),
    onChange: () => {
      paintState();
      clearTimeout(timer);
      timer = setTimeout(() => {
        if (view.example && editor.getText() !== examples.find((e) => e.id === view.example).text) {
          view.example = null;
          paintControls();
        }
        if (!view.trace || view.step === "source") paintTrace();
        tell();
      }, 300);
    },
  });
  $("layers").addEventListener("click", (event) => {
    const layer = event.target.closest("[data-layer]")?.dataset.layer;
    if (layer && layer !== view.layer) open(examples.find((e) => e.layer === layer));
  });
  $("examples").addEventListener("change", (event) => {
    const example = examples.find((e) => e.id === event.target.value);
    if (example) open(example);
  });
  $("machines").addEventListener("change", (event) => {
    const machine = machines.find((m) => m.id === event.target.value);
    if (machine) {
      view.machine = machine.text;
      paintControls();
      compile();
    }
  });
  $("inputs").addEventListener("input", () => {
    paintState();
    tell();
  });
  $("inputs").addEventListener("keydown", (event) => {
    if (event.key === "Enter") compile();
  });
  $("compile").addEventListener("click", compile);
  $("adopt").addEventListener("click", () => {
    const step = view.shown.steps[view.shown.index];
    open({
      layer: step.layer,
      text: step.text,
      machine: view.machine,
      inputs: $("inputs").value.replaceAll(" ", "\n"),
    });
  });
  $("details").addEventListener("click", () => {
    const on = $("dock").classList.toggle("is-open");
    $("details").textContent = on ? "Hide details" : "Details";
    $("details").setAttribute("aria-expanded", String(on));
  });
  $("machine-open").addEventListener("click", () => $("machine-dialog").showModal());
  $("machine-dialog").addEventListener("click", (event) => {
    if (event.target === $("machine-dialog") || event.target.closest(".close-dialog")) {
      $("machine-dialog").close();
      if (!isCompiled()) compile();
    }
  });
  $("splitter").addEventListener("pointerdown", (event) => {
    event.preventDefault();
    $("splitter").setPointerCapture(event.pointerId);
    const box = $("workbench").getBoundingClientRect();
    const move = (e) =>
      $("workbench").style.setProperty(
        "--split",
        `${Math.min(80, Math.max(20, (100 * (e.clientX - box.left)) / box.width))}%`,
      );
    $("splitter").addEventListener("pointermove", move);
    $("splitter").addEventListener(
      "pointerup",
      () => $("splitter").removeEventListener("pointermove", move),
      { once: true },
    );
  });
  addEventListener("keydown", (event) => {
    if (
      !view.shown ||
      event.target.closest?.(".cm-editor, input, select, dialog, .code-view, .diagram-view")
    )
      return;
    const key =
      event.key === "ArrowRight"
        ? view.shown.nextKey
        : event.key === "ArrowLeft"
          ? view.shown.prevKey
          : null;
    if (key) {
      event.preventDefault();
      view.step = key;
      view.mark = null;
      paintTrace();
    }
  });
  open(start);
}
