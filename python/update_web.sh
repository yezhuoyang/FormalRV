#!/bin/sh
# Copy the drawing and Explorer modules of the website, and its example programs, into the package:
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
