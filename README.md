# `pio-ai` — Physics-Informed Ordinal AI, Ordinal Information Limits & Allostatic Hypergraph Neural ODEs

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-0B2545.svg)](https://opensource.org/licenses/Apache-2.0)
[![Lean 4.14.0 & Pytest CI](https://github.com/johelpadilla/pio-ai/actions/workflows/ci_lean_and_pages.yml/badge.svg)](https://github.com/johelpadilla/pio-ai/actions/workflows/ci_lean_and_pages.yml)
[![Paradigm Review](https://zenodo.org/badge/DOI/10.5281/zenodo.24706592.svg)](https://doi.org/10.5281/zenodo.24706592)
[![Ordinal Limits](https://zenodo.org/badge/DOI/10.5281/zenodo.24764534.svg)](https://doi.org/10.5281/zenodo.24764534)
[![Universal Nu2709](https://zenodo.org/badge/DOI/10.5281/zenodo.25340727.svg)](https://doi.org/10.5281/zenodo.25340727)
[![Live Interactive Studio](https://img.shields.io/badge/Live_Scaling_Explorer-Air--Gapped_HTML5-1E8449.svg)](https://johelpadilla.github.io/pio-ai/)

**Author:** Johel Padilla-Villanueva, DrPH (`ORCID: 0000-0002-5797-6931`)  
Department of Environmental Health, Graduate School of Public Health, Medical Sciences Campus, University of Puerto Rico, San Juan, PR, USA (`joel.padilla2@upr.edu`)

> **Launch Interactive Scaling Explorer ($\nu_{\mathrm{RECD}} = \ln 3 / \ln(3/2)$, Zero Install):** [**johelpadilla.github.io/pio-ai**](https://johelpadilla.github.io/pio-ai/) (or open [`docs/index.html`](docs/index.html) offline)

`pio-ai` unifies the reference algorithms and machine-checked operational criteria (`C1–C9`, verified across **Lean 4.14.0** with `0 sorry`) of the **Physics-Informed Ordinal AI (PIO-AI)** and **Ordinal Information Limits** series:

1. **Ordinal Information Limits Sandwich (`ordinal_limits`)** (`10.5281/zenodo.24764534`, `10.5281/zenodo.24769660`):
   - Global-rank lag-1 detectors (`vdw_lag1`, `spearman_lag1`, `kendall_lag1`) vs. short Bandt–Pompe pattern detectors (`neg_perm_entropy`, `mono_frac_d3`), demonstrating linear Fisher efficiency loss $e_3(\phi) \sim (2/\pi^2)(1-\phi) \to 0$ near critical slowing down (`klein_d3_fisher_efficiency`).
   - Exact location-scale Wijsman log-likelihood ratio ceiling $\Lambda_M$ (`wijsman_affine_llr`) and trend-invariant ceiling $\Lambda_{M_B}$ (`wijsman_trend_llr`).
   - Orthogonal linear detrending (`detrend_linear`) rescuing benign seasonal ramp inversions (`Scheffer AUROC < 0.50`), plus **Operational Criterion `C9`** (`criterion_c9_diagnostic`).
2. **Core `RECD`, Cancellation Decomposition & Differentiable `PIO-Loss` (`core_recd_tau`)** (`10.5281/zenodo.24670307`):
   - Exact operational gate $g(\tau_s)$ with $[0.41, 0.50)$ stutter-invariant closure, edge-shift cancellation $D_E = |\bar{\Delta}_E| + C_E$ ($\kappa = C_E / D_E$), smooth `PIO-Loss` with exact analytical Jacobian (`soft_pio_loss_and_grad`), and circular-shift surrogate certificates (`circular_shift_null_gate`, `level3_excess3`).
3. **Dual-Clock Allostatic & Directed Triadic Hypergraph `PIO-ODE` (`hypergraph_ode`)** (`10.5281/zenodo.24692968`, `24695324`, `24705650`, `24728190`):
   - Fast-slow causal allostatic filter with `(1 - |g|)` anti-scar shield and exact `NaN` missing-sensor semigroup (`allostatic_detrend_and_resilience`).
   - Multi-lag directed epicenter localization (`CSI-PIO`, `CSI-PIO³`, `EPI-PIO`, `EPI-PIO³`) reversing downstream variance-amplifier illusions (`compute_csi_pio3_and_hyper_epi_pio`) and 64-bit `POPCNT³` 8-cell synergy (`bitwise_popcnt3_cube_uint64`).

> **Doctrinal Guardrail (*Summa Tau Sistemica* Tomus I–IV):** `excess3 = 0.6 * Syn + 0.4 * Surp` is an exportable order-3 methodological synergy indicator (Tomus IV); it must never be conflated with ontological act (Tomus I), Partial Information Decomposition (PID), or interventional causality.

---

## Installation & CLI Demo

```bash
pip install pio-ai
pio-ai demo
```

---

## Quickstart

```python
import numpy as np
import pio_ai

rng = np.random.default_rng(42)
X_window = rng.normal(size=(8, 48))

# 1. Global van der Waerden lag-1 vs Wijsman affine-invariant ceiling Lambda_M
vdw_scores = pio_ai.vdw_lag1(X_window, detrend=True)
lambda_m = pio_ai.wijsman_affine_llr(X_window, phi0=0.45, phi1=0.85)

# 2. Exact cancellation-aware differentiable PIO-Loss & analytical gradient
Y_hat = rng.normal(size=(32, 4))
C_target, tau_s = pio_ai.kendall_taub_matrix(Y_hat)
loss, grad_Y = pio_ai.soft_pio_loss_and_grad(Y_hat, C_target)

# 3. RECD-gated Parseval-Walsh spectrometer & Zero-RNG G^2 triadic null tower
u1 = np.tile([0, 0, 1, 1], 40)
u2 = np.tile([0, 1, 0, 1], 40)
nt = pio_ai.zero_rng_triadic_null_tower(u1, u2, u1 ^ u2)
print(nt["triadic_share"], nt["z_perm_triad"], nt["discourse_plane"])
```

---

## Machine-Checked Lean 4.14.0 Crosswalk (`0 sorry`, `#print axioms` CI Audited)

Formal verification modules in [`lean/`](lean/) are audited on every commit against pure **Lean 4.14.0**:

| Formal Module in `lean/` | Zenodo DOI | Primary Guarantees Verified (`0 sorry`) | `pio_ai` Python Module |
| :--- | :--- | :--- | :--- |
| `06_PIOAICore_GeneralFramework.lean` | `10.5281/zenodo.24670307` | `RECD` stutter-band closure, smooth `PIO-Loss` $\to$ discrete sandwich, `Res_pair` $\leftrightarrow$ `excess³` tracking & `C5` | `core_recd_tau`, `level3_excess3` |
| `12_TriadicHypergraphPIOODE.lean` | `10.5281/zenodo.24728190` | Dyadic blindness vs. `CSI-PIO³` / `POPCNT³` co-root rescue, chain-rule clone annihilation $S_{\mathrm{dir}}$ & `C8` | `hypergraph_ode` |
| `13_OrdinalInformationLimit.lean` | `10.5281/zenodo.24764534` | 4-tier Neyman–Pearson/Wijsman Ordinal Sandwich $\Lambda_\rho \le \Lambda_M$, Klein $V_4$ $d=3$ efficiency loss $e_3(\phi)\to 0$ & ramp rescue | `ordinal_limits` |
| `18_OrdinalEventRenormalization.lean` | `10.5281/zenodo.25176199` | $\mathrm{Diff}_+(\mathbb{R})^d$ copula limits, Fourier–Walsh `maj₃` identity, $\lambda_{\mathrm{RECD}} = 3/2$ & RG non-commutativity | `core_recd_tau` |
| `20_ClockShearHodgeRG.lean` | `10.5281/zenodo.25220984` | Local clock sheaves, Hodge–Helmholtz clock-shear decomposition, Betti-1 annular obstruction & $\lambda_{\mathrm{ST}} = 9/4$ | `hypergraph_ode` |
| `22_UniversalExponentNu2709.lean` | `10.5281/zenodo.25340727` | Universal scaling exponent $\nu_{\mathrm{RECD}} \in (2.70951, 2.70952)$, Poincaré–Koenigs master function & Markov RG $\mathcal{G}_3(r)$ | `docs/index.html` Explorer |
| `26_WalshParseval...lean` | Companion Core | 6-part `BarrierRescueCertificate`, `RECD`-stutter-invariant Parseval–Walsh shares, $K_{12Y}^{\mathrm{int}}$ & Zero-RNG $G^2$ tower | `walsh_null_tower` |

---

## Citation

```bibtex
@article{padilla_villanueva_2026_pio_ai_review,
  author    = {Padilla-Villanueva, Johel},
  title     = {{From Systemic Tau and the Discrete Extramental Clock to Directed Allostatic Physics-Informed Ordinal AI and Scar-Free Neuromorphic Self-Repair: A Machine-Checked Synthesis}},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24706592},
  url       = {https://doi.org/10.5281/zenodo.24706592}
}
```
