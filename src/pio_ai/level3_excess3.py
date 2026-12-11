"""
level3_excess3.py
Implements the canonical Level-3 beyond-pairwise synergistic surplus specification
(DOI: 10.5281/zenodo.21385937 & Summa Tau Sistemica Tomus IV) and Slot C3b/C4
circular-shift surrogate verification (DOI: 10.5281/zenodo.23633230 §3.4, §3.6, §3.7):

  TC(t)      = sum_i H(S[:, i]) - H(S[:, 1..N])         [bits]
  I_pair(t)  = (N - 1) * mean_{i<j} MI(S[:, i]; S[:, j]) [bits]
  Syn(t)     = max(TC(t) - I_pair(t), 0)
  Surp(t)    = sum_s p_obs(s) * max(log2(p_obs(s) / prod_i p_i(s_i)), 0)
  excess3(t) = 0.6 * Syn(t) + 0.4 * Surp(t)             [FIXED A PRIORI CONTRACT M-IV-5]
  Phi3(t)    = 1{excess3(t) > theta3}                   [secondary binary tick only]
"""

from __future__ import annotations
from dataclasses import dataclass
import numpy as np


# Fixed a priori contract M-IV-5 (NEVER tuned on scientific target datasets)
ALPHA_SYN_FIXED: float = 0.6
ALPHA_SURP_FIXED: float = 0.4


@dataclass(frozen=True)
class Excess3Readout:
    tc_bits: float
    i_pair_bits: float
    syn_bits: float
    surp_bits: float
    excess3: float
    phi3: int
    n_samples: int


@dataclass(frozen=True)
class CertifiedPIOAlarm:
    """
    Python mirror of `PIOAICore.CertifiedPIOAlarm` (Theorem 13, Slot C4):
    Separates raw estimator readout from frozen protocol & surrogate null certificate.
    """
    claim_name: str
    is_beyond_pairwise: bool
    observed_contrast: float
    protocol_surrogates_b: int
    alpha_level: float
    exceed_count: int
    p_monte_carlo: float
    triggered: bool


def bandt_pompe_symbols(X: np.ndarray, m: int = 3, delay: int = 1) -> np.ndarray:
    """
    Encodes multivariate series X (T x N) into Bandt-Pompe ordinal pattern symbols
    in {0, ..., m!-1}^N of embedding dimension m=3 and delay.
    """
    T, N = X.shape
    span = (m - 1) * delay
    if T <= span:
        raise ValueError(f"Series length T={T} too short for m={m}, delay={delay}")
    T_eff = T - span
    if m != 3:
        raise ValueError("Canonical Level-3 reference contract uses m=3.")

    x0 = X[0 : T_eff, :]
    x1 = X[delay : T_eff + delay, :]
    x2 = X[2 * delay : T_eff + 2 * delay, :]

    # Deterministic tie-breaking via tiny index offset (standard stable rank order)
    c01 = (x0 <= x1).astype(np.int32)
    c12 = (x1 <= x2).astype(np.int32)
    c02 = (x0 <= x2).astype(np.int32)
    # Map each of the 6 valid permutations of 3 elements to {0..5}
    raw_code = c01 * 4 + c12 * 2 + c02  # values in {0, 2, 3, 4, 5, 7}
    lut = np.array([0, 0, 1, 2, 3, 4, 4, 5], dtype=np.int32)
    return lut[raw_code]


def _entropy_bits_from_counts(counts: np.ndarray, total: int) -> float:
    pos = counts[counts > 0].astype(np.float64) / float(total)
    return float(-np.sum(pos * np.log2(pos)))


def compute_excess3_window(
    S_win: np.ndarray,
    alphabet_size: int = 6,
    theta3: float = 0.08,
) -> Excess3Readout:
    """
    Exact plug-in computation of TC, I_pair, Syn, Surp, excess3, and secondary Phi3
    on an integer symbol matrix S_win of shape (W, N) with symbols in {0..alphabet_size-1}.
    Matches Appendix A pseudocode & Section 3.5 toy example of 10.5281/zenodo.21385937.
    """
    W, N = S_win.shape
    if W == 0:
        return Excess3Readout(0.0, 0.0, 0.0, 0.0, 0.0, 0, 0)

    # Marginal distributions and entropies
    marg_probs = np.zeros((N, alphabet_size), dtype=np.float64)
    h_marg = np.zeros(N, dtype=np.float64)
    for i in range(N):
        cnt = np.bincount(S_win[:, i], minlength=alphabet_size)
        marg_probs[i] = cnt / float(W)
        h_marg[i] = _entropy_bits_from_counts(cnt, W)

    # Joint tuple encoding in base `alphabet_size`
    powers = (alphabet_size ** np.arange(N, dtype=np.int64))
    joint_codes = S_win.astype(np.int64) @ powers
    uniq_codes, joint_counts = np.unique(joint_codes, return_counts=True)
    h_joint = _entropy_bits_from_counts(joint_counts, W)

    tc_bits = float(np.sum(h_marg) - h_joint)

    # Pairwise MI baseline: I_pair = (N - 1) * mean_{i<j} MI(i, j)
    mi_list = []
    for i in range(N):
        for j in range(i + 1, N):
            pair_codes = S_win[:, i] * alphabet_size + S_win[:, j]
            p_cnt = np.bincount(pair_codes, minlength=alphabet_size * alphabet_size)
            h_ij = _entropy_bits_from_counts(p_cnt, W)
            mi_ij = max(h_marg[i] + h_marg[j] - h_ij, 0.0)
            mi_list.append(mi_ij)
    i_pair_bits = float((N - 1) * np.mean(mi_list)) if mi_list else 0.0

    syn_bits = max(tc_bits - i_pair_bits, 0.0)

    # Independence surprise: sum_s p_obs(s) * max(log2(p_obs(s) / prod_i p_i(s_i)), 0)
    surp_bits = 0.0
    for code, cnt in zip(uniq_codes, joint_counts):
        p_obs = float(cnt) / float(W)
        p_ind = 1.0
        rem = int(code)
        for i in range(N):
            sym_i = rem % alphabet_size
            rem //= alphabet_size
            p_ind *= marg_probs[i, sym_i]
        if p_ind > 0.0 and p_obs > p_ind:
            surp_bits += p_obs * float(np.log2(p_obs / p_ind))

    excess3_val = ALPHA_SYN_FIXED * syn_bits + ALPHA_SURP_FIXED * surp_bits
    phi3_val = 1 if excess3_val > theta3 else 0
    return Excess3Readout(
        tc_bits=tc_bits,
        i_pair_bits=i_pair_bits,
        syn_bits=syn_bits,
        surp_bits=surp_bits,
        excess3=excess3_val,
        phi3=phi3_val,
        n_samples=W,
    )


def mean_sliding_excess3(
    S: np.ndarray,
    window: int = 16,
    stride: int = 4,
    alphabet_size: int = 6,
    theta3: float = 0.08,
) -> tuple[float, float]:
    """Returns (mean_continuous_excess3, mean_phi3_occupancy) across sliding windows of S."""
    T = S.shape[0]
    if T < window:
        ro = compute_excess3_window(S, alphabet_size=alphabet_size, theta3=theta3)
        return ro.excess3, float(ro.phi3)
    ex_vals = []
    phi_vals = []
    for start in range(0, T - window + 1, stride):
        ro = compute_excess3_window(
            S[start : start + window], alphabet_size=alphabet_size, theta3=theta3
        )
        ex_vals.append(ro.excess3)
        phi_vals.append(ro.phi3)
    return float(np.mean(ex_vals)), float(np.mean(phi_vals))


def circular_shift_null_gate(
    S_pre: np.ndarray,
    S_post: np.ndarray,
    rng: np.random.Generator,
    n_surrogates: int = 99,
    window: int = 16,
    stride: int = 4,
    alphabet_size: int = 6,
    alpha: float = 0.05,
    claim_name: str = "Order3_Synergistic_Regime_Shift",
) -> CertifiedPIOAlarm:
    """
    Slot C3b & C4 Certified Surrogate Null Gate (23633230 §3.6 & 21385937 §6.2):
    Evaluates the FULL contrast statistic T_obs = |excess3_post - excess3_pre| against
    independent circular-shift surrogates applied separately within each module & half,
    preserving exact within-module marginals & circular autocorrelation (Theorem 11)
    while destroying cross-module alignment.
    """
    ex_pre, _ = mean_sliding_excess3(S_pre, window=window, stride=stride, alphabet_size=alphabet_size)
    ex_post, _ = mean_sliding_excess3(S_post, window=window, stride=stride, alphabet_size=alphabet_size)
    t_obs = abs(ex_post - ex_pre)

    N = S_pre.shape[1]
    exceed = 0
    for _ in range(n_surrogates):
        S_pre_b = np.empty_like(S_pre)
        S_post_b = np.empty_like(S_post)
        for j in range(N):
            sh_pre = int(rng.integers(0, max(len(S_pre), 1)))
            sh_post = int(rng.integers(0, max(len(S_post), 1)))
            S_pre_b[:, j] = np.roll(S_pre[:, j], sh_pre)
            S_post_b[:, j] = np.roll(S_post[:, j], sh_post)
        b_pre, _ = mean_sliding_excess3(S_pre_b, window=window, stride=stride, alphabet_size=alphabet_size)
        b_post, _ = mean_sliding_excess3(S_post_b, window=window, stride=stride, alphabet_size=alphabet_size)
        if abs(b_post - b_pre) >= t_obs - 1e-12:
            exceed += 1

    p_mc = float(1 + exceed) / float(n_surrogates + 1)
    return CertifiedPIOAlarm(
        claim_name=claim_name,
        is_beyond_pairwise=True,
        observed_contrast=float(ex_post - ex_pre),
        protocol_surrogates_b=n_surrogates,
        alpha_level=alpha,
        exceed_count=exceed,
        p_monte_carlo=p_mc,
        triggered=bool(p_mc <= alpha),
    )
