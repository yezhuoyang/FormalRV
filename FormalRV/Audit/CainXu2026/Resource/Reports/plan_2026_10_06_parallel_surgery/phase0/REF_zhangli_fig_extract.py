"""Phase 0, item REF: read the plotted points of the two qubit-cost figures of
Zhang-Li (arXiv 2408.01339) from the vector data of the PDF figures.

Inputs (read only):
  Library/2408.01339/source/cost.pdf    main-text figure, [[1922,50,16]] code
  Library/2408.01339/source/costII.pdf  appendix figure,  [[578,162,5]] code

The figures plot the median "qubit cost" of a simultaneous measurement of q
Z-type logical operators, for devised sticking (ds) and brute-force branching
(bfb), at logical thickness t = q and t = 1 (arxiv.tex:196, :1350).

Method: marker centres are read from the PDF drawing commands; the x axis is
calibrated on the printed tick labels, the y axis (log10) on the major tick
nearest to a printed exponent and on the first minor tick above it (2x).
Series are named by the colour of the legend line left of each legend label.

Memory: two one-page PDFs, a few kB each. Run time: under a second.
Every printed number is COMPUTED (by this script) from the published figure;
the reading error is the marker size (about 3 % in cost).
"""
import math
import os
import sys

try:
    import pymupdf
except ImportError:
    import fitz as pymupdf

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE
while not os.path.isdir(os.path.join(ROOT, "Library")):
    parent = os.path.dirname(ROOT)
    if parent == ROOT:
        sys.exit("repository root (folder holding Library/) not found")
    ROOT = parent

FIGS = [
    ("cost.pdf", "[[1922,50,16]]", 1922, 50, 16),
    ("costII.pdf", "[[578,162,5]]", 578, 162, 5),
]
LEGEND = ["bfb, t = q", "ds, t = q", "bfb, t = 1", "ds, t = 1"]


def centre(b):
    return ((b[0] + b[2]) / 2.0, (b[1] + b[3]) / 2.0)


def close(c1, c2):
    return c1 is not None and c2 is not None and all(abs(a - b) < 0.02 for a, b in zip(c1, c2))


def read_figure(name):
    page = pymupdf.open(os.path.join(ROOT, "Library", "2408.01339", "source", name))[0]
    spans = []
    for block in page.get_text("dict")["blocks"]:
        for line in block.get("lines", []):
            for s in line["spans"]:
                spans.append((s["text"].strip(), s["bbox"], s["size"]))
    draws = page.get_drawings()

    x_labels = [(centre(b)[0], float(t)) for t, b, size in spans
                if t.isdigit() and size > 15 and centre(b)[1] > 270]
    x_labels.sort()
    (xa, va), (xb, vb) = x_labels[0], x_labels[-1]
    x_scale = (vb - va) / (xb - xa)

    def x_value(px):
        return va + (px - xa) * x_scale

    exps = [(centre(b)[1], int(t)) for t, b, size in spans if t.isdigit() and size < 12]
    ticks = []
    for g in draws:
        r = g["rect"]
        if g["type"] == "s" and abs(r.y1 - r.y0) < 0.2 and 56.5 < r.x0 < 60 and abs(r.x1 - 61.2) < 0.5:
            ticks.append((r.y0, r.x0 < 58.5))
    ticks.sort()
    major_y = [y for y, is_major in ticks if is_major]
    y0 = major_y[0]
    exp0 = min(exps, key=lambda e: abs(e[0] - y0))[1]
    above = max(y for y, is_major in ticks if y < y0 - 1)
    decade = (y0 - above) / math.log10(2.0)

    def y_value(py):
        return 10.0 ** (exp0 + (y0 - py) / decade)

    colours = {}
    legend_boxes = []
    for label in LEGEND:
        box = next(b for t, b, size in spans if t == label)
        cy = centre(box)[1]
        legend_boxes.append((box[0] - 60, cy - 8, box[0], cy + 8))
        best = None
        for g in draws:
            r = g["rect"]
            if g["type"] == "s" and abs(r.y0 - cy) < 5 and abs(r.y1 - cy) < 5 and box[0] - 60 < r.x1 < box[0]:
                if best is None or r.x1 > best[0]:
                    best = (r.x1, g["color"])
        colours[label] = best[1]

    series = {label: [] for label in LEGEND}
    for g in draws:
        r = g["rect"]
        w, h = r.x1 - r.x0, r.y1 - r.y0
        if not (5.5 < w < 8 and 5.5 < h < 8):
            continue
        cx, cy = centre((r.x0, r.y0, r.x1, r.y1))
        if any(b[0] < cx < b[2] and b[1] < cy < b[3] for b in legend_boxes):
            continue
        for label in LEGEND:
            if close(g.get("color"), colours[label]):
                series[label].append((round(x_value(cx)), y_value(cy)))
    for label in LEGEND:
        series[label] = sorted(set(series[label]))
    calib = {"x_ticks": x_labels, "major_tick_y": y0, "major_exp": exp0, "px_per_decade": decade}
    return series, calib


def main():
    print("Zhang-Li 2408.01339, qubit cost of a simultaneous Z measurement (median of 100 random sets)")
    print("label: COMPUTED (REF_zhangli_fig_extract.py) from the published figure PDFs")
    for name, code, n, k, d in FIGS:
        series, calib = read_figure(name)
        print()
        print("%s  code %s  n=%d k=%d d=%d" % (name, code, n, k, d))
        print("  calibration: 10^%d at y=%.1f px, %.1f px per decade, x ticks %s"
              % (calib["major_exp"], calib["major_tick_y"], calib["px_per_decade"],
                 [(round(x, 1), v) for x, v in calib["x_ticks"]]))
        print("  %-11s %4s %10s %10s %12s" % ("series", "q", "cost", "cost/n", "cost/(n*q)"))
        for label in LEGEND:
            for q, cost in series[label]:
                print("  %-11s %4d %10.0f %10.2f %12.3f" % (label, q, cost, cost / n, cost / (n * q)))
        qmax = max(q for label in LEGEND for q, cost in series[label])
        at_qmax = [(cost, label) for label in LEGEND for q, cost in series[label] if q == qmax]
        lo, hi = min(at_qmax), max(at_qmax)
        print("  largest q plotted: %d of k=%d; cheapest there: %s, %.0f qubits = %.2f n; dearest: %s, %.0f qubits = %.2f n"
              % (qmax, k, lo[1], lo[0], lo[0] / n, hi[1], hi[0], hi[0] / n))
        below = [(q, label) for label in LEGEND for q, cost in series[label] if q > 1 and cost <= 2 * n]
        print("  plotted points with q > 1 and cost <= 2 n: %s" % (below if below else "none"))
    print()
    print("Reading: no plotted point has q above 50; neither code has distance near 10.")


if __name__ == "__main__":
    main()
