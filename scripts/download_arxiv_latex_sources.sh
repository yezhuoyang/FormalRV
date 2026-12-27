#!/bin/sh
# Fetch the arXiv source bundle of each audited paper into Library/<paper>/, which is not tracked:
# the downloaded file as raw_source.eprint, its contents under source/.
#
# Usage, from the repository root:
#   sh scripts/download_arxiv_latex_sources.sh [DESTINATION]      (DESTINATION defaults to Library)
set -u

root=${1:-Library}
agent="arxiv-latex-source-downloader/1.0 (research use)"

# folder, arXiv identifier with its version
papers="
CainXu2026 2603.28627v1
GidneyEkera2021 1905.09749v3
Gidney2025 2505.15917v1
Pinnacle_webster-2026 2602.11457v2
Babbush2026 2603.28846v2
Xu2024 2308.08648v1
Peng2022 2204.07112v1
"

# A bundle that is one file, not an archive, is kept as source.tex when it is LaTeX, else as source.dat.
single_name() {
  if head -c 4096 "$1" | grep -q 'documentclass'; then echo source.tex; else echo source.dat; fi
}

echo "$papers" | while read -r folder id; do
  [ -n "$folder" ] || continue
  dir=$root/$folder
  raw=$dir/raw_source.eprint
  mkdir -p "$dir"
  echo "$id -> $dir"
  if ! curl --fail --silent --show-error --location --retry 3 --retry-delay 5 --max-time 90 \
      --user-agent "$agent" --output "$raw" "https://arxiv.org/e-print/$id"; then
    echo "  ERROR: download failed"
    sleep 3
    continue
  fi
  rm -rf "$dir/source"
  mkdir -p "$dir/source"
  if tar -xf "$raw" -C "$dir/source" 2>/dev/null; then
    # Links inside an archive are not kept.
    find "$dir/source" -type l -exec rm -f {} +
    echo "  extracted: source bundle"
  elif gzip -dc "$raw" > "$dir/source/unpacked" 2>/dev/null; then
    name=$(single_name "$dir/source/unpacked")
    mv "$dir/source/unpacked" "$dir/source/$name"
    echo "  extracted: single gzipped file as $name"
  else
    rm -f "$dir/source/unpacked"
    name=$(single_name "$raw")
    cp "$raw" "$dir/source/$name"
    echo "  kept: plain file as $name"
  fi
  sleep 3
done
echo "Sources are under: $root"
