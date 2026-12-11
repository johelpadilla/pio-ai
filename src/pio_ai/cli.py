"""
pio_ai.cli
Command-line verification & live demonstration of Criteria C1-C9 for `pio-ai`.
"""

from __future__ import annotations

import argparse

import numpy as np

from . import (
    __version__,
    cancellation_decomposition,
    criterion_c9_diagnostic,
    kendall_taub_matrix,
    klein_d3_fisher_efficiency,
    mann_whitney_auroc,
    neg_perm_entropy,
    recd_tick_and_clock,
    scheffer_level,
    vdw_lag1,
    wijsman_affine_llr,
)


def _sim_ar1(rng: np.random.Generator, n_ep: int, w: int, phi: float, ramp_sd: float = 0.0) -> np.ndarray:
    x = np.zeros((n_ep, w), dtype=np.float64)
    for i in range(n_ep):
        e = rng.normal(0.0, 1.0, size=w)
        s = 0.0
        for t in range(w):
            s = phi * s + e[t]
            x[i, t] = s
        if ramp_sd > 0.0:
            slope = rng.normal(0.0, ramp_sd)
            x[i] += slope * np.linspace(-1.0, 1.0, w)
    return x


def cmd_demo() -> None:
    print("=" * 78)
    print(f"  PIO-AI v{__version__} — Physics-Informed Ordinal AI & Ordinal Limits SDK (Apache-2.0)")
    print("  Author: Johel Padilla-Villanueva, DrPH (ORCID: 0000-0002-5797-6931)")
    print("=" * 78)

    rng = np.random.default_rng(2026)
    x_pos = _sim_ar1(rng, 120, 48, phi=0.86, ramp_sd=0.0)
    x_neg = _sim_ar1(rng, 120, 48, phi=0.45, ramp_sd=4.0)  # Benign seasonal ramps on negatives!
    y = np.concatenate([np.ones(120), np.zeros(120)])
    x_all = np.vstack([x_pos, x_neg])

    auc_wijsman = mann_whitney_auroc(y, wijsman_affine_llr(x_all, 0.45, 0.86))
    auc_vdw_det = mann_whitney_auroc(y, vdw_lag1(x_all, detrend=True))
    auc_pe3_det = mann_whitney_auroc(y, neg_perm_entropy(x_all, d=3, detrend=True))
    auc_sch_raw = mann_whitney_auroc(y, scheffer_level(x_all, detrend=False))
    auc_sch_det = mann_whitney_auroc(y, scheffer_level(x_all, detrend=True))
    eff95 = klein_d3_fisher_efficiency(0.95)["relative_efficiency_monotone"]

    print("\n[1] Ordinal Information Limits Sandwich & Benign-Ramp Rescue (W=48, 240 episodes):")
    print(
        f"    Detrended vdW lag-1 AUROC = {auc_vdw_det:.4f} vs -PE_3 = {auc_pe3_det:.4f} "
        f"(d=3 efficiency at phi=0.95: {eff95*100:.2f}%)"
    )
    print(
        f"    Raw Scheffer CSD under benign ramps = {auc_sch_raw:.4f} (< 0.50!) -> "
        f"Detrended Scheffer = {auc_sch_det:.4f} | Wijsman ceiling = {auc_wijsman:.4f}"
    )

    c_base = np.eye(4)
    c_cur = np.eye(4)
    c_cur[0, 1] = c_cur[1, 0] = 0.55
    c_cur[2, 3] = c_cur[3, 2] = -0.55
    canc = cancellation_decomposition(c_cur, c_base)
    _, _, t_recd = recd_tick_and_clock(np.array([0.62, 0.45, 0.44, 0.70]))
    c9 = criterion_c9_diagnostic(np.array([0.0, 0.0, 0.2, 0.0]), np.array([0.35, 0.41, 0.44, 0.39]), sigma_cal_drift=2.8)
    print("\n[2] Cancellation (kappa=1), RECD Stutter Closure, and Criterion C9 Diagnostic:")
    print(f"    |Delta_signed| = { abs(canc.delta_signed):.4f} vs D_E = {canc.d_e:.4f} (kappa = {canc.kappa:.3f})")
    print(f"    RECD intrinsic clock across [0.62, 0.45, 0.44, 0.70]: {np.round(t_recd, 3).tolist()}")
    print(
        f"    Criterion C9 short-window Clock-1 zero fraction = {c9['clock1_zero_truncation_fraction']*100:.1f}% "
        f"-> Autonomous D_{{E,det}} active = {c9['c9c_use_autonomous_detrended_clock2']}"
    )
    print("=" * 78)


def main() -> None:
    parser = argparse.ArgumentParser(prog="pio-ai", description="PIO-AI Reference SDK CLI")
    parser.add_argument("--version", action="version", version=f"pio-ai {__version__}")
    sub = parser.add_subparsers(dest="cmd")
    sub.add_parser("demo", help="Run Ordinal Information Limits & PIO-AI C1-C9 live demonstration")
    parser.parse_args()
    cmd_demo()


if __name__ == "__main__":
    main()
