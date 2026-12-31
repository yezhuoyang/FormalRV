#!/bin/sh
# Copy the drawing and Explorer modules of the website, its example programs and the results of the audits into the
# package:
#   sh python/update_web.sh PATH_TO_FormalRVWeb
set -eu
site="$1/site/dist"
target="$(cd "$(dirname "$0")" && pwd)/src/formalrv/web/site"
for file in \
  diagram/expr.js diagram/syntax.js diagram/circuit.js diagram/index.js diagram/view.js diagram/diagram.css \
  explore/trace-model.js explore/workbench.js explore/explore.css \
  highlight.js styles.css assets/vendor/codemirror.js assets/vendor/codemirror.LICENSE.txt
do
  mkdir -p "$(dirname "$target/$file")"
  tr -d '\r' < "$site/$file" > "$target/$file"
done

# The Explorer's example programs, without the stored compiles.
${PYTHON:-python3} - "$site/explore" "$target/examples.json" <<'PYTHON'
import json, pathlib, sys

site, target = map(pathlib.Path, sys.argv[1:])
examples = []
for entry in json.loads((site / "index.json").read_text("utf-8"))["examples"]:
    trace = json.loads((site / "traces" / f"{entry['id']}.json").read_text("utf-8"))
    examples.append(
        {
            "id": entry["id"].replace("-", "_"),
            "group": entry["group"],
            "title": entry["title"],
            "about": entry["blurb"],
            "layer": entry["layer"],
            "text": trace["source"]["text"],
            "machine": entry["machine"],
            "inputs": trace["options"]["inputs"],
        }
    )
target.write_text(json.dumps(examples, ensure_ascii=False, indent=1) + "\n", "utf-8", newline="\n")
PYTHON

# What the audits of the papers and the designs have found, without the parts that only the maps show.
${PYTHON:-python3} - "$site" "$target/results.json" <<'PYTHON'
import json, pathlib, sys

site, target = map(pathlib.Path, sys.argv[1:])
read = lambda name: json.loads((site / name).read_text("utf-8"))
gap, designs = read("gap/data/index.json"), read("codesign/data/index.json")
audits = {entry["id"]: entry for entry in read("data/audits.json")["records"]}
stages = lambda entry: {one["key"]: one["seconds"] for one in entry["stages"]}
common = ("name", "variant", "problem", "hardware", "expected")


def paper(entry):
    audit = audits[entry["id"]]
    return {
        **{key: entry[key] for key in common},
        "code": audit["codeDetail"] or audit["code"],
        "paper": {key: audit["paper"][key] for key in ("title", "url", "qubits", "time", "basis")},
        "qubits": audit["peakQubits"],
        "stages": stages(entry),
        "runs": audit["runs"],
        "summary": audit["summary"],
        "caveat": audit["caveat"],
    }


def design(entry):
    return {
        **{key: entry[key] for key in common},
        "baseline": entry["baseline"],
        "qubits": entry["peakQubits"],
        "stages": {"baseline" if key == "paper" else key: s for key, s in stages(entry).items()},
        "summary": entry["idea"],
        "caveat": entry["cost"],
    }


results = {
    "revision": gap["sourceRevision"],
    "date": gap["snapshotDate"],
    "papers": {entry["id"]: paper(entry) for entry in gap["papers"]},
    "designs": {entry["id"]: design(entry) for entry in designs["designs"]},
}
target.write_text(json.dumps(results, ensure_ascii=False, indent=1) + "\n", "utf-8", newline="\n")
PYTHON
