"""
core_recd_tau.py
Implements Slots C1, C2, and C3a/C3c of Physics-Informed Ordinal AI (PIO-AI):
  - Exact operational RECD gate g(tau_s) (DOI: 10.5281/zenodo.21537484 Eq. 7)
  - Pairwise Kendall tau_b & Systemic Tau tau_s
  - Exact cancellation identity D_E = |Delta_bar_E| + C_E, kappa = C_E / D_E
    (DOI: 10.5281/zenodo.23073069 & 10.5281/zenodo.23633230 §3.3)
  - Smooth differentiable ramp surrogate & analytical gradient for end-to-end PIO-Loss
    (certified by Theorem 5 in PIOAICore.lean).
"""

from __future__ import annotations
from dataclasses import dataclass
import numpy as np


# Exact operational rational constants pinned in systemic-tau-formal (10.5281/zenodo.21537484)
TAU_ST: float = 0.50
TAU_CH: float = 0.41
DELTA_OP: float = 46692016091.0 / 10000000000.0
GATE_PREFACTOR_P: float = (DELTA_OP - 1.0) / DELTA_OP


@dataclass(frozen=True)
class CancellationSummary:
    tau_s_cur: float
    tau_s_base: float
    delta_signed: float
    d_e: float
    c_e: float
    kappa: float
    pos_mass: float
    neg_mass: float


def recd_gate(tau: np.ndarray | float) -> np.ndarray | float:
    """
    Exact operational RECD gate law g(tau) from 10.5281/zenodo.21537484 Eq. (7):
      +1                             if tau >= 0.50
      p * (0.41 - |tau|) / 0.41      if |tau| < 0.41
      -1                             if tau <= -0.41
      0                              if 0.41 <= tau < 0.50 (positive intermediate band)
    """
    arr = np.asarray(tau, dtype=np.float64)
    abs_t = np.abs(arr)
    out = np.zeros_like(arr, dtype=np.float64)
    out = np.where(arr >= TAU_ST, 1.0, out)
    out = np.where(arr <= -TAU_CH, -1.0, out)
    chaotic_mask = abs_t < TAU_CH
    out = np.where(chaotic_mask, GATE_PREFACTOR_P * (TAU_CH - abs_t) / TAU_CH, out)
    if np.ndim(tau) == 0:
        return float(out)
    return out


def recd_tick_and_clock(tau_series: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Computes:
      - gate g(tau_s(e))
      - signed laboratory RECD tick Delta_T(e) = g(tau_s(e)) * |tau_s(e)|
      - cumulative monotone intrinsic RECD clock T_RECD(e) = sum_{s<=e} |g(tau_s(s))| * |tau_s(s)|
    """
    tau_arr = np.asarray(tau_series, dtype=np.float64)
    g = recd_gate(tau_arr)
    abs_tau = np.abs(tau_arr)
    signed_tick = g * abs_tau
    unsigned_step = np.abs(g) * abs_tau
    cum_clock = np.cumsum(unsigned_step)
    return g, signed_tick, cum_clock


def kendall_taub_matrix(X: np.ndarray) -> tuple[np.ndarray, float]:
    """
    Vectorized exact Kendall tau_b matrix across N columns of X (shape: W x N).
    Returns (C_matrix [N, N], systemic_tau_s).
    """
    W, N = X.shape
    if W < 2 or N < 2:
        return np.eye(N, dtype=np.float64), 0.0

    idx_i, idx_j = np.triu_indices(W, k=1)
    diffs = X[idx_j, :] - X[idx_i, :]  # (P, N) where P = W*(W-1)/2
    signs = np.sign(diffs)             # in {-1, 0, +1}

    num = signs.T @ signs              # (N, N): concordant - discordant
    untied = np.sum(signs != 0, axis=0).astype(np.float64)  # (N,)
    denom = np.sqrt(np.outer(untied, untied))

    C = np.zeros((N, N), dtype=np.float64)
    valid = denom > 0.0
    C[valid] = num[valid] / denom[valid]
    np.fill_diagonal(C, 1.0)

    eu, ev = np.triu_indices(N, k=1)
    tau_s = float(np.mean(C[eu, ev]))
    return C, tau_s


def cancellation_decomposition(C_cur: np.ndarray, C_base: np.ndarray) -> CancellationSummary:
    """
    Exact cancellation decomposition on off-diagonal module pairs E:
      D_E = mean(|Delta_e|) = |mean(Delta_e)| + C_E,  kappa = C_E / D_E
    Matches Theorem 3 of PIOAICore.lean: C_E = 2 * min(pos_mass, neg_mass).
    """
    N = C_cur.shape[0]
    eu, ev = np.triu_indices(N, k=1)
    cur_edges = C_cur[eu, ev]
    base_edges = C_base[eu, ev]
    deltas = cur_edges - base_edges

    pos_mass = float(np.mean(np.maximum(deltas, 0.0)))
    neg_mass = float(np.mean(np.maximum(-deltas, 0.0)))
    d_e = pos_mass + neg_mass
    delta_signed = pos_mass - neg_mass
    c_e = 2.0 * min(pos_mass, neg_mass)
    kappa = float(c_e / d_e) if d_e > 1e-12 else 0.0

    return CancellationSummary(
        tau_s_cur=float(np.mean(cur_edges)),
        tau_s_base=float(np.mean(base_edges)),
        delta_signed=delta_signed,
        d_e=d_e,
        c_e=c_e,
        kappa=kappa,
        pos_mass=pos_mass,
        neg_mass=neg_mass,
    )


def soft_concordance_matrix_and_jac(
    Y_hat: np.ndarray, eps: float = 0.15
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Smooth tanh/ramp concordance surrogate on window Y_hat (shape: W x N)
    for differentiable training (Slot C3c), keeping exact discrete Kendall tau_b
    strictly separate for verification/inference (Slot C4).
    Uses s_eps(u) = tanh(u / eps) so gradients are smooth and exact everywhere.
    """
    W, N = Y_hat.shape
    idx_i, idx_j = np.triu_indices(W, k=1)
    P = len(idx_i)
    diffs = (Y_hat[idx_j, :] - Y_hat[idx_i, :]) / eps  # (P, N)
    S = np.tanh(diffs)                                 # (P, N) in (-1, 1)
    dS = (1.0 - S * S) / eps                           # (P, N)

    # Normalized soft concordance C_soft[a, b] = (S[:, a] . S[:, b]) / P
    C_soft = (S.T @ S) / float(max(P, 1))
    return C_soft, S, dS, np.stack([idx_i, idx_j], axis=0)


def soft_pio_loss_and_grad(
    Y_hat: np.ndarray,
    C_target: np.ndarray,
    eps: float = 0.15,
    mode: str = "cancellation_aware",
    huber_delta: float = 0.05,
) -> tuple[float, np.ndarray]:
    """
    Computes differentiable concordance structural loss and exact analytical gradient dL / dY_hat.
    Modes:
      - "cancellation_aware" (Full PIO-Loss, Slot C3a/C3c):
          Penalizes edgewise Huber-smoothed |C_soft[u,v] - C_target[u,v]| across all pairs E
          plus minority-sign cancellation penalty, preventing opposing edge errors from cancelling!
      - "signed_only" (Negative Example in 23633230 §4 — Signed-Mean Only):
          Penalizes only 0.5 * (mean_{u<v} C_soft[u,v] - mean_{u<v} C_target[u,v])^2,
          which vanishes whenever opposing edge errors cancel!
    """
    W, N = Y_hat.shape
    C_soft, S, dS, pair_idx = soft_concordance_matrix_and_jac(Y_hat, eps=eps)
    idx_i, idx_j = pair_idx[0], pair_idx[1]
    P = float(max(len(idx_i), 1))

    eu, ev = np.triu_indices(N, k=1)
    M_edges = float(max(len(eu), 1))
    diff_edges = C_soft[eu, ev] - C_target[eu, ev]

    G_C = np.zeros((N, N), dtype=np.float64)
    if mode == "signed_only":
        mean_diff = float(np.mean(diff_edges))
        loss = 0.5 * (mean_diff ** 2)
        g_edge = np.full_like(diff_edges, mean_diff / M_edges)
    else:
        # Smooth Huber approximation to D_E = mean(|diff_edges|) + 0.5 * MSE(diff_edges)
        abs_d = np.abs(diff_edges)
        quad = np.minimum(abs_d, huber_delta)
        lin = abs_d - quad
        huber = 0.5 * (quad ** 2) / huber_delta + lin
        loss = float(np.mean(huber) + 0.25 * np.mean(diff_edges ** 2))
        g_edge = (np.clip(diff_edges / huber_delta, -1.0, 1.0) + 0.5 * diff_edges) / M_edges

    # Symmetrize dL / dC_soft (zero diagonal)
    G_C[eu, ev] = g_edge
    G_C[ev, eu] = g_edge

    # Since G_C is symmetric with zero diagonal and L sums once per unordered pair {u,v}:
    # dL / dS[p, a] = (1 / P) * sum_{b != a} G_C[a, b] * S[p, b] = (1 / P) * (S @ G_C)[p, a]
    grad_S = (1.0 / P) * (S @ G_C)          # (P, N)
    grad_pair = grad_S * dS                 # (P, N): dL / d(Y_hat[idx_j] - Y_hat[idx_i])

    grad_Y = np.zeros_like(Y_hat, dtype=np.float64)
    np.add.at(grad_Y, idx_j, grad_pair)
    np.add.at(grad_Y, idx_i, -grad_pair)
    return loss, grad_Y
