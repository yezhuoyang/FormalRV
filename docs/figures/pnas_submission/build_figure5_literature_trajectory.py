from __future__ import annotations

import csv
import math
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
MASTER = HERE / "figure5_literature_trajectory_points.csv"

PANELS = {
    "atoms": {"target": 10_000.0, "fit": "log", "floor": None, "ceiling": None},
    "latency": {"target": 10.0, "fit": "log", "floor": 0.05, "ceiling": None},
    "throughput": {"target": 10_000_000.0, "fit": "log", "floor": None, "ceiling": None},
    "cultivation": {"target": 80.0, "fit": "logit", "floor": 0.5, "ceiling": 99.5},
    "ccz_rate": {"target": 1_653.4392, "fit": "log", "floor": None, "ceiling": None},
    "rsa_qubits": {"target": 10_000.0, "fit": "log", "floor": 1_000.0, "ceiling": None},
    "bandwidth": {"target": 10_000_000.0, "fit": "log", "floor": None, "ceiling": None},
}

LABEL_YSHIFT = {
    "Bernien17": -5,
    "Chiu25": -5,
    "Bluvstein24": 6,
    "Bluvstein26": -8,
    "Liyanage23": -5,
    "Liu26": -5,
    "Yang26": 4,
    "Wu23": -8,
    "Barber25": 0,
    "Ziad25": 8,
    "Chamberland20": -5,
    "Gidney23": 5,
    "Gidney24": -7,
    "Kim26": 4,
    "Gidney25": 4,
    "CainXu26": -5,
    "Fowler12": 4,
    "OGorman17": 4,
    "Gheorghiu19": 4,
    "GidneyEkera21": -5,
    "CainXu26-SE": -5,
    "CainXu26-TE": 4,
    "Krinner22": -6,
    "Google23": 5,
    "Acharya25": -7,
    "Caune26": -6,
    "Das22-AFS": 5,
    "Camps24": -7,
}

PANEL_LABEL_YSHIFT = {
    ("throughput", "Wu23"): -10,
    ("throughput", "Barber25"): -1,
    ("throughput", "Ziad25"): 8,
    ("throughput", "Liu26"): 12,
    ("throughput", "Yang26"): -12,
}

MANUAL_LABELS = {
    ("throughput", "Barber25"),
    ("throughput", "Ziad25"),
    ("throughput", "Liu26"),
    ("throughput", "Yang26"),
}


def read_rows() -> list[dict[str, str]]:
    with MASTER.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def write_points(panel: str, rows: list[dict[str, str]], selected: bool) -> None:
    suffix = "fitpoints" if selected else "context"
    path = HERE / f"figure5_{panel}_{suffix}.csv"
    subset = [r for r in rows if r["panel"] == panel and (r["include_in_fit"] == "1") == selected]
    with path.open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f)
        out.writerow(["year", "value", "label", "label_yshift"])
        for r in subset:
            yshift = PANEL_LABEL_YSHIFT.get((panel, r["citekey"]), LABEL_YSHIFT.get(r["citekey"], 2))
            label = "" if (panel, r["citekey"]) in MANUAL_LABELS else r["citekey"]
            out.writerow([r["year"], r["value"], label, yshift])


def transform(values: np.ndarray, kind: str) -> np.ndarray:
    if kind == "log":
        return np.log(values)
    p = np.clip(values / 100.0, 1e-6, 1 - 1e-6)
    return np.log(p / (1 - p))


def inverse(values: np.ndarray, kind: str) -> np.ndarray:
    if kind == "log":
        return np.exp(values)
    return 100.0 / (1.0 + np.exp(-values))


def fit_panel(panel: str, rows: list[dict[str, str]]) -> dict[str, float]:
    cfg = PANELS[panel]
    selected = [r for r in rows if r["panel"] == panel and r["include_in_fit"] == "1"]
    years = np.array([float(r["year"]) for r in selected], dtype=float)
    values = np.array([float(r["value"]) for r in selected], dtype=float)
    x = years - 2020.0
    z = transform(values, cfg["fit"])
    slope, intercept = np.polyfit(x, z, 1)
    residual = z - (intercept + slope * x)
    sigma = float(np.sqrt(np.sum(residual**2) / max(1, len(z) - 2))) if len(z) > 2 else 0.0

    grid = np.arange(max(2010.0, float(np.min(years))), 2030.0001, 0.25)
    center_z = intercept + slope * (grid - 2020.0)
    center = inverse(center_z, cfg["fit"])
    low = inverse(center_z - sigma, cfg["fit"])
    high = inverse(center_z + sigma, cfg["fit"])
    if cfg["floor"] is not None:
        center = np.maximum(center, cfg["floor"])
        low = np.maximum(low, cfg["floor"])
        high = np.maximum(high, cfg["floor"])
    if cfg["ceiling"] is not None:
        center = np.minimum(center, cfg["ceiling"])
        low = np.minimum(low, cfg["ceiling"])
        high = np.minimum(high, cfg["ceiling"])

    out_path = HERE / f"figure5_{panel}_extrapolation.csv"
    with out_path.open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f)
        out.writerow(["year", "fit", "low", "high", "target"])
        for year, fit, lo, hi in zip(grid, center, low, high):
            out.writerow([f"{year:.2f}", f"{fit:.9g}", f"{lo:.9g}", f"{hi:.9g}", f"{cfg['target']:.9g}"])

    estimate_2030 = float(center[-1])
    return {
        "n": float(len(selected)),
        "slope_per_year": float(slope),
        "residual_sigma_transformed": sigma,
        "estimate_2030": estimate_2030,
        "target": float(cfg["target"]),
    }


def write_summary(results: dict[str, dict[str, float]]) -> None:
    path = HERE / "figure5_literature_extrapolation_summary.csv"
    with path.open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f)
        out.writerow(["panel", "fit_points", "slope_per_year_transformed", "scatter_sigma_transformed", "fit_2030", "formalrv_target"])
        for panel, result in results.items():
            out.writerow([
                panel,
                int(result["n"]),
                f"{result['slope_per_year']:.8g}",
                f"{result['residual_sigma_transformed']:.8g}",
                f"{result['estimate_2030']:.9g}",
                f"{result['target']:.9g}",
            ])


def main() -> None:
    rows = read_rows()
    results: dict[str, dict[str, float]] = {}
    for panel in PANELS:
        write_points(panel, rows, selected=True)
        write_points(panel, rows, selected=False)
        results[panel] = fit_panel(panel, rows)
    write_summary(results)


if __name__ == "__main__":
    main()
