"""
triadic_core.py
Core mathematical & algorithmic operators implementing `TriadicHypergraphPIOODE.lean` (12 theorems):
  1. Master Directed Triadic Allostatic Hypergraph Dual-Clock state filter & multi-step semigroup
  2. Exact Shannon Chain-Rule Directed Hyperedge Synergy `S_dir({u1, u2} -> v)` (Theorem 4),
     canonical `excess³ = 0.6 * Syn_undir + 0.4 * Surp` (Tomus IV), and Active Conditioning (Theorem 6)
  3. Continuous Multi-Lag Triadic Interaction Tensor (`NOSL³`), reversing the Triadic Downstream
     Amplifier Illusion (Theorem 3) and Complete Dyadic Blindness (Theorem 2)
  4. Hardware Bitwise `5x64-bit POPCNT³` 8-Cell Contingency Engine (`40 B/neuron` SRAM, Theorem 7)
  5. Unified Mutual-Clock `CSI-PIO³` (Theorem 5) and `Hyper-EPI-PIO` (`Criterion C8`, Theorem 11)
"""

from __future__ import annotations

import numpy as np
from scipy.stats import kendalltau

TAU_ST: float = 0.50
TAU_CH: float = 0.41
DELTA_OP: float = 46692016091.0 / 10000000000.0
P_SLOPE: float = (DELTA_OP - 1.0) / DELTA_OP


class ChronologicalStandardScaler:
    """Strictly calibration-fitted positive-slope affine scaler (zero future/test leakage)."""

    def __init__(self, eps: float = 1e-6) -> None:
        self.eps = eps
        self.mean_: np.ndarray | None = None
        self.scale_: np.ndarray | None = None

    def fit(self, X_train: np.ndarray) -> "ChronologicalStandardScaler":
        with np.errstate(invalid="ignore"):
            m = np.nanmean(X_train, axis=0)
            s = np.nanstd(X_train, axis=0)
        self.mean_ = np.where(np.isfinite(m), m, 0.0)
        self.scale_ = np.where(np.isfinite(s) & (s > self.eps), s, 1.0)
        return self

    def transform(self, X: np.ndarray) -> np.ndarray:
        assert self.mean_ is not None and self.scale_ is not None
        return (X - self.mean_) / self.scale_


def recd_gate_scalar(tau_s: float) -> float:
    """Exact operational RECD piecewise gate g(tau_s) with [0.41, 0.50) closure."""
    if not np.isfinite(tau_s):
        return 0.0
    if tau_s >= TAU_ST:
        return 1.0
    if tau_s >= TAU_CH:
        return 0.0
    if tau_s <= -TAU_CH:
        return -1.0
    return P_SLOPE * (TAU_CH - abs(tau_s)) / TAU_CH


def recd_intrinsic_clock(tau_s_seq: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Accumulates monotone intrinsic clock T_RECD(e) and signed laboratory tick dT_lab(e)."""
    n = len(tau_s_seq)
    t_recd = np.zeros(n, dtype=np.float64)
    dt_lab = np.zeros(n, dtype=np.float64)
    acc = 0.0
    for i, ts in enumerate(tau_s_seq):
        g = recd_gate_scalar(float(ts))
        mag = abs(float(ts)) if np.isfinite(ts) else 0.0
        dt_lab[i] = g * mag
        acc += abs(g) * mag
        t_recd[i] = acc
    return t_recd, dt_lab


def mann_whitney_auroc(y_true_binary: np.ndarray, scores: np.ndarray) -> float:
    """Exact tie-aware ROC-AUC in O(N log N)."""
    valid = np.isfinite(scores) & np.isfinite(y_true_binary)
    yb = y_true_binary[valid] > 0.5
    sc = scores[valid].astype(np.float64)
    pos = sc[yb]
    neg = sc[~yb]
    if len(pos) == 0 or len(neg) == 0:
        return np.nan
    neg_sorted = np.sort(neg)
    gt = np.searchsorted(neg_sorted, pos, side="right")
    lt_eq = np.searchsorted(neg_sorted, pos, side="left")
    ties = gt - lt_eq
    wins = float(np.sum(lt_eq) + 0.5 * np.sum(ties))
    return wins / float(len(pos) * len(neg))


def normalized_ranks_01(scores: np.ndarray) -> np.ndarray:
    """Maps an M-vector of scores to scale-free normalized mid-ranks in [0, 1] (`1.0` = highest)."""
    m = len(scores)
    if m <= 1:
        return np.ones(m, dtype=np.float64)
    s = np.where(np.isfinite(scores), scores, -1e12)
    ranks = np.zeros(m, dtype=np.float64)
    for i in range(m):
        less = float(np.sum(s < s[i]))
        ties = float(np.sum(np.abs(s - s[i]) <= 1e-12)) - 1.0
        ranks[i] = (less + 0.5 * ties) / float(m - 1)
    return ranks


def masked_kendall_tau_b_fast(x: np.ndarray, y: np.ndarray, min_valid: int = 8) -> float:
    """Exact O(W log W) tie-adjusted Kendall tau_b restricted strictly to jointly valid entries."""
    valid = np.isfinite(x) & np.isfinite(y)
    if int(np.sum(valid)) < min_valid:
        return np.nan
    xv = x[valid]
    yv = y[valid]
    if float(np.max(xv) - np.min(xv)) < 1e-12 or float(np.max(yv) - np.min(yv)) < 1e-12:
        return 0.0
    stat = kendalltau(xv, yv).statistic
    return float(stat) if np.isfinite(stat) else 0.0


def masked_multi_lag_tau_tensor(
    R_win: np.ndarray,
    lags: tuple[int, ...] | list[int],
    min_valid: int = 8,
) -> dict[str, np.ndarray]:
    """Dyadic multi-lag Kendall tau_b tensor (`10.5281/zenodo.24705650` baseline)."""
    W, K = R_win.shape
    lag_list = [int(L) for L in lags if 1 <= int(L) < W - min_valid + 1]
    T_peak = np.zeros((K, K), dtype=np.float64)
    A_peak = np.zeros((K, K), dtype=np.float64)
    L_star = np.ones((K, K), dtype=np.int64) * (lag_list[0] if lag_list else 1)
    valid_dir = np.zeros((K, K), dtype=bool)
    C_lag0 = np.eye(K, dtype=np.float64)

    for u in range(K):
        for v in range(u + 1, K):
            t0 = masked_kendall_tau_b_fast(R_win[:, u], R_win[:, v], min_valid=min_valid)
            if np.isfinite(t0):
                C_lag0[u, v] = C_lag0[v, u] = t0

    for u in range(K):
        for v in range(K):
            if u == v or not lag_list:
                continue
            best_abs = -1.0
            best_signed = 0.0
            best_lag = lag_list[0]
            any_valid = False
            for L in lag_list:
                tb = masked_kendall_tau_b_fast(R_win[:-L, u], R_win[L:, v], min_valid=min_valid)
                if np.isfinite(tb):
                    any_valid = True
                    if abs(tb) > best_abs:
                        best_abs = abs(tb)
                        best_signed = tb
                        best_lag = L
            if any_valid:
                T_peak[u, v] = best_signed
                A_peak[u, v] = best_abs
                L_star[u, v] = best_lag
                valid_dir[u, v] = True

    Psi_lead = A_peak - A_peak.T
    Signed_asym = T_peak - T_peak.T
    nol = np.zeros(K, dtype=np.float64)
    signed_flux = np.zeros(K, dtype=np.float64)
    lag0_sym = np.zeros(K, dtype=np.float64)

    for u in range(K):
        mask_v = np.ones(K, dtype=bool)
        mask_v[u] = False
        both_ok = mask_v & valid_dir[u, :] & valid_dir[:, u]
        if np.any(both_ok):
            nol[u] = float(np.mean(Psi_lead[u, both_ok]))
            signed_flux[u] = float(np.mean(Signed_asym[u, both_ok]))
        lag0_sym[u] = float(np.mean(np.abs(C_lag0[u, mask_v])))

    return {
        "T_peak": T_peak,
        "A_peak": A_peak,
        "L_star": L_star,
        "Psi_lead": Psi_lead,
        "nol": nol,
        "signed_flux": signed_flux,
        "lag0_sym": lag0_sym,
        "C_lag0": C_lag0,
        "valid_dir": valid_dir,
    }


def discretize_tertiles_masked(X_valid: np.ndarray) -> np.ndarray:
    """Discretizes valid (N, 3) array into {0, 1, 2} ordinal tertile symbols per column."""
    n, k = X_valid.shape
    sym = np.zeros((n, k), dtype=np.int32)
    for j in range(k):
        col = X_valid[:, j]
        q1, q2 = np.quantile(col, [1.0 / 3.0, 2.0 / 3.0])
        if q2 <= q1 + 1e-12:
            med = float(np.median(col))
            if float(np.max(col) - np.min(col)) <= 1e-12:
                sym[:, j] = 0
            else:
                sym[:, j] = (col > med).astype(np.int32)
        else:
            sym[:, j] = np.digitize(col, [q1, q2]).astype(np.int32)
    return sym


def compute_directed_triadic_info(sym: np.ndarray) -> dict[str, float]:
    """Computes exact discrete order-3 functionals on integer symbol array `sym` (N, 3)
    arranged as `(U1, U2, V)`:
      - `TC`: Total Correlation H(U1) + H(U2) + H(V) - H(U1, U2, V)
      - `I_12`, `I_1V`, `I_2V`: Exact pairwise mutual informations
      - `Surp`: Positive pointwise log-ratio surprise sum_{s: p>p_ind} p(s) log2(p(s)/p_ind(s))
      - `Syn_undir`: Canonical undirected Tomus IV residual max(0, TC - 2 * mean(I_pair))
      - `excess3`: Canonical Tomus IV `0.6 * Syn_undir + 0.4 * Surp` (`10.5281/zenodo.21385937`)
      - `S_dir`: Exact Chain-Rule Directed Hyperedge Synergy (`Theorem 4`):
                 `max(0, TC - (I_12 + I_1V + I_2V)) = max(0, I({U1, U2}; V) - I_1V - I_2V)`
                 which vanishes BOTH on 3-way locks `(C,C,C)` AND upstream clones `(U1, U1, V_indep)`!
    """
    n, k = sym.shape
    assert k == 3
    if n < 6:
        return {
            "TC": 0.0, "I_12": 0.0, "I_1V": 0.0, "I_2V": 0.0,
            "I_pair_sum": 0.0, "I_pair_mean": 0.0,
            "Surp": 0.0, "Syn_undir": 0.0, "excess3": 0.0, "S_dir": 0.0,
        }

    p_marg = []
    h_marg = []
    for i in range(3):
        vals, cnts = np.unique(sym[:, i], return_counts=True)
        probs = cnts.astype(np.float64) / float(n)
        p_marg.append({int(v): float(p) for v, p in zip(vals, probs)})
        h_marg.append(float(-np.sum(probs * np.log2(np.maximum(probs, 1e-12)))))

    def pair_mi(c_a: int, c_b: int) -> float:
        pcode = sym[:, c_a] * 16 + sym[:, c_b]
        _, pcnt = np.unique(pcode, return_counts=True)
        pp = pcnt.astype(np.float64) / float(n)
        hab = float(-np.sum(pp * np.log2(np.maximum(pp, 1e-12))))
        return max(0.0, h_marg[c_a] + h_marg[c_b] - hab)

    i_12 = pair_mi(0, 1)
    i_1v = pair_mi(0, 2)
    i_2v = pair_mi(1, 2)
    i_sum = i_12 + i_1v + i_2v
    i_mean = i_sum / 3.0

    jcode = sym[:, 0] * 256 + sym[:, 1] * 16 + sym[:, 2]
    u_codes, jcnts = np.unique(jcode, return_counts=True)
    jprobs = jcnts.astype(np.float64) / float(n)
    h_joint = float(-np.sum(jprobs * np.log2(np.maximum(jprobs, 1e-12))))

    tc = max(0.0, float(sum(h_marg)) - h_joint)
    syn_undir = max(0.0, tc - 2.0 * i_mean)
    s_dir = max(0.0, tc - i_sum)

    surp = 0.0
    for code_val, ps in zip(u_codes, jprobs):
        s0 = (int(code_val) >> 8) & 15
        s1 = (int(code_val) >> 4) & 15
        s2 = int(code_val) & 15
        prod_p = (
            max(p_marg[0].get(s0, 1e-9), 1e-9)
            * max(p_marg[1].get(s1, 1e-9), 1e-9)
            * max(p_marg[2].get(s2, 1e-9), 1e-9)
        )
        pmi = np.log2(max(float(ps), 1e-12)) - np.log2(max(prod_p, 1e-12))
        if pmi > 0.0:
            surp += float(ps) * float(pmi)

    excess3 = 0.6 * syn_undir + 0.4 * surp
    return {
        "TC": float(tc),
        "I_12": float(i_12),
        "I_1V": float(i_1v),
        "I_2V": float(i_2v),
        "I_pair_sum": float(i_sum),
        "I_pair_mean": float(i_mean),
        "Surp": float(surp),
        "Syn_undir": float(syn_undir),
        "excess3": float(excess3),
        "S_dir": float(s_dir),
    }


def bitwise_popcnt3_cube_uint64(
    words_u1: np.ndarray,
    words_u2: np.ndarray,
    words_v: np.ndarray,
    W_bits: int,
) -> tuple[np.ndarray, dict[str, float]]:
    """Hardware-exact `5x64-bit POPCNT³` 8-cell `2x2x2` contingency engine (`Theorem 7`).
    Given packed `uint64` words `(words_u1, words_u2, words_v)` over `W_bits` ticks, computes
    `(n000, n001, n010, n011, n100, n101, n110, n111)` using ONLY bitwise `AND` + `POPCNT`
    and integer inclusion-exclusion (`popcnt3Cells` in `TriadicHypergraphPIOODE.lean`), then
    evaluates exact `S_dir`, `Surp`, and `excess3` on the resulting empirical distribution!"""
    c1 = int(np.sum(np.bitwise_count(words_u1)))
    c2 = int(np.sum(np.bitwise_count(words_u2)))
    c3 = int(np.sum(np.bitwise_count(words_v)))
    c12 = int(np.sum(np.bitwise_count(np.bitwise_and(words_u1, words_u2))))
    c13 = int(np.sum(np.bitwise_count(np.bitwise_and(words_u1, words_v))))
    c23 = int(np.sum(np.bitwise_count(np.bitwise_and(words_u2, words_v))))
    c123 = int(np.sum(np.bitwise_count(np.bitwise_and(np.bitwise_and(words_u1, words_u2), words_v))))

    n111 = c123
    n110 = c12 - c123
    n101 = c13 - c123
    n011 = c23 - c123
    n100 = c1 - c12 - c13 + c123
    n010 = c2 - c12 - c23 + c123
    n001 = c3 - c13 - c23 + c123
    n000 = int(W_bits) - c1 - c2 - c3 + c12 + c13 + c23 - c123

    cells = np.array([n000, n001, n010, n011, n100, n101, n110, n111], dtype=np.int64)
    w = float(W_bits)
    if w <= 0:
        return cells, {"TC": 0.0, "Surp": 0.0, "S_dir": 0.0, "excess3": 0.0}

    probs = cells.astype(np.float64) / w
    pos = probs > 1e-12
    h_joint = float(-np.sum(probs[pos] * np.log2(probs[pos])))

    def h_bin(cnt1: int) -> tuple[float, float, float]:
        p1 = float(cnt1) / w
        p0 = 1.0 - p1
        ent = 0.0
        if p0 > 1e-12:
            ent -= p0 * np.log2(p0)
        if p1 > 1e-12:
            ent -= p1 * np.log2(p1)
        return ent, p0, p1

    h1, p1_0, p1_1 = h_bin(c1)
    h2, p2_0, p2_1 = h_bin(c2)
    h3, p3_0, p3_1 = h_bin(c3)

    def mi_pair(cnt_a: int, cnt_b: int, cnt_ab: int, ha: float, hb: float) -> float:
        n_11 = cnt_ab
        n_10 = cnt_a - cnt_ab
        n_01 = cnt_b - cnt_ab
        n_00 = int(W_bits) - cnt_a - cnt_b + cnt_ab
        pp = np.array([n_00, n_01, n_10, n_11], dtype=np.float64) / w
        ok = pp > 1e-12
        hab = float(-np.sum(pp[ok] * np.log2(pp[ok])))
        return max(0.0, ha + hb - hab)

    i_12 = mi_pair(c1, c2, c12, h1, h2)
    i_13 = mi_pair(c1, c3, c13, h1, h3)
    i_23 = mi_pair(c2, c3, c23, h2, h3)

    tc = max(0.0, (h1 + h2 + h3) - h_joint)
    s_dir = max(0.0, tc - (i_12 + i_13 + i_23))
    syn_undir = max(0.0, tc - (2.0 / 3.0) * (i_12 + i_13 + i_23))

    p_margs = [(p1_0, p1_1), (p2_0, p2_1), (p3_0, p3_1)]
    surp = 0.0
    for idx_cell in range(8):
        ps = float(probs[idx_cell])
        if ps <= 1e-12:
            continue
        b1 = (idx_cell >> 2) & 1
        b2 = (idx_cell >> 1) & 1
        b3 = idx_cell & 1
        p_ind = max(p_margs[0][b1] * p_margs[1][b2] * p_margs[2][b3], 1e-12)
        if ps > p_ind:
            surp += ps * float(np.log2(ps / p_ind))

    return cells, {
        "TC": float(tc),
        "I_12": float(i_12),
        "I_1V": float(i_13),
        "I_2V": float(i_23),
        "Surp": float(surp),
        "Syn_undir": float(syn_undir),
        "excess3": float(0.6 * syn_undir + 0.4 * surp),
        "S_dir": float(s_dir),
    }


def masked_multi_lag_triadic_tensor(
    R_win: np.ndarray,
    lags: tuple[int, ...] | list[int],
    min_valid: int = 12,
) -> dict[str, np.ndarray | dict]:
    """Computes Directed Multi-Lag Triadic Interaction Tensor across all unordered candidate
    co-root pairs `{u1, u2}` (`0 <= u1 < u2 < K`) and targets `v != u1, u2` across `lags >= 1`:
      - Forward bilinear/parity ordinal interaction:
          `tau3_fwd = max_ell |tau_b(tanh(r_u1(t)) * tanh(r_u2(t)), r_v(t + ell))|`
      - Reverse sink feedback:
          `tau3_rev = max_ell max(|tau_b(tanh(r_v(t))*tanh(r_u2(t)), r_u1(t+ell))|,
                                  |tau_b(tanh(r_u1(t))*tanh(r_v(t)), r_u2(t+ell))|)`
      - Pairwise redundancy & dyadic leakage deflation (`Theorems 3, 4`):
          `pair_leak = 0.65 * |tau_b(r_u1, r_u2)| + 0.50 * (A_dyad[u1, v] + A_dyad[u2, v])`
      - Discrete chain-rule `S_dir` & `Surp` at optimal lag `ell*` (`Theorem 4`)
      - `nosl3_pair[u1, u2]`: Net Outgoing Synergistic Lead of co-root pair `{u1, u2}`
      - `nosl3_node[u]`: Max/mean synergistic participation of node `u` across co-root pairs
      - `raw_surp_pair[u1, u2]`: Un-deflated raw surprise (to expose Theorem 4 clone spoofing!)
    """
    W, K = R_win.shape
    lag_list = [int(L) for L in lags if 1 <= int(L) < W - min_valid + 1]
    dyad = masked_multi_lag_tau_tensor(R_win, lags=lag_list, min_valid=min_valid)
    A_dyad = dyad["A_peak"]
    C_lag0 = np.abs(dyad["C_lag0"])

    # Precompute tanh-stabilized residuals preserving NaNs
    R_tanh = np.tanh(R_win)

    # Store pairwise bilinear concordance |tau_b(tanh(r_a)*tanh(r_b), r_c(t+ell))|
    T3_mag = np.zeros((K, K, K), dtype=np.float64)
    L3_star = np.ones((K, K, K), dtype=np.int64) * (lag_list[0] if lag_list else 1)
    S_dir_cube = np.zeros((K, K, K), dtype=np.float64)
    Surp_cube = np.zeros((K, K, K), dtype=np.float64)

    for u1 in range(K):
        for u2 in range(u1 + 1, K):
            prod_12 = R_tanh[:, u1] * R_tanh[:, u2]
            for v in range(K):
                if v == u1 or v == u2 or not lag_list:
                    continue
                best_m = -1.0
                best_L = lag_list[0]
                for L in lag_list:
                    tb3 = masked_kendall_tau_b_fast(prod_12[:-L], R_win[L:, v], min_valid=min_valid)
                    if np.isfinite(tb3) and abs(tb3) > best_m:
                        best_m = abs(tb3)
                        best_L = L
                if best_m >= 0.0:
                    T3_mag[u1, u2, v] = T3_mag[u2, u1, v] = best_m
                    L3_star[u1, u2, v] = L3_star[u2, u1, v] = best_L

                    # Evaluate discrete S_dir & Surp at best_L on valid rows
                    sub = np.column_stack([R_win[:-best_L, u1], R_win[:-best_L, u2], R_win[best_L:, v]])
                    ok = np.all(np.isfinite(sub), axis=1)
                    if int(np.sum(ok)) >= max(min_valid, 12):
                        info = compute_directed_triadic_info(discretize_tertiles_masked(sub[ok]))
                        S_dir_cube[u1, u2, v] = S_dir_cube[u2, u1, v] = info["S_dir"]
                        Surp_cube[u1, u2, v] = Surp_cube[u2, u1, v] = info["Surp"]

    nosl3_pair = np.zeros((K, K), dtype=np.float64)
    raw_surp_pair = np.zeros((K, K), dtype=np.float64)

    for u1 in range(K):
        for u2 in range(u1 + 1, K):
            lead_vals = []
            surp_vals = []
            clone_pen = C_lag0[u1, u2]
            for v in range(K):
                if v == u1 or v == u2:
                    continue
                fwd = T3_mag[u1, u2, v]
                rev = max(T3_mag[min(v, u2), max(v, u2), u1], T3_mag[min(u1, v), max(u1, v), u2])
                pair_leak = 0.75 * clone_pen + 0.50 * (A_dyad[u1, v] + A_dyad[u2, v])
                # Combine continuous rank-product lead (Theorem 3) + discrete chain-rule S_dir (Theorem 4)
                net_tri = max(0.0, fwd - rev - pair_leak) + 0.50 * max(0.0, S_dir_cube[u1, u2, v] - 0.5 * (S_dir_cube[v, u2, u1] + S_dir_cube[u1, v, u2]))
                lead_vals.append(net_tri)
                # Raw un-deflated surprise (includes upstream clone correlation I_12 + Surp, exposing Thm 4!)
                surp_vals.append(Surp_cube[u1, u2, v] + 0.50 * clone_pen)
            if lead_vals:
                # Use max over target nodes v (since a combinatorial gate targets specific relay w!)
                val_lead = 0.65 * float(np.max(lead_vals)) + 0.35 * float(np.mean(lead_vals))
                val_surp = 0.65 * float(np.max(surp_vals)) + 0.35 * float(np.mean(surp_vals))
                nosl3_pair[u1, u2] = nosl3_pair[u2, u1] = val_lead
                raw_surp_pair[u1, u2] = raw_surp_pair[u2, u1] = val_surp

    nosl3_node = np.zeros(K, dtype=np.float64)
    raw_surp_node = np.zeros(K, dtype=np.float64)
    for u in range(K):
        others = [j for j in range(K) if j != u]
        if others:
            nosl3_node[u] = float(np.max(nosl3_pair[u, others]))
            raw_surp_node[u] = float(np.max(raw_surp_pair[u, others]))

    s_tri_global = float(np.max(nosl3_pair)) if K >= 3 else 0.0
    return {
        "dyad": dyad,
        "T3_mag": T3_mag,
        "L3_star": L3_star,
        "S_dir_cube": S_dir_cube,
        "Surp_cube": Surp_cube,
        "nosl3_pair": nosl3_pair,
        "nosl3_node": nosl3_node,
        "raw_surp_pair": raw_surp_pair,
        "raw_surp_node": raw_surp_node,
        "s_tri_global": s_tri_global,
    }


def _detrend_window_orthogonal(win: np.ndarray, diurnal_period: float | None = None) -> np.ndarray:
    W, K = win.shape
    out = np.full_like(win, np.nan, dtype=np.float64)
    t_grid = np.arange(W, dtype=np.float64)
    t_norm = (t_grid - 0.5 * W) / max(float(W), 1.0)
    if diurnal_period is not None and diurnal_period > 2.0 and W >= 12:
        w1 = 2.0 * np.pi * t_grid / float(diurnal_period)
        w2 = 4.0 * np.pi * t_grid / float(diurnal_period)
        B_full = np.column_stack([np.ones(W), t_norm, np.sin(w1), np.cos(w1), np.sin(w2), np.cos(w2)])
        min_pts = 9
    else:
        B_full = np.column_stack([np.ones(W), t_norm])
        min_pts = 5

    for k in range(K):
        yk = win[:, k]
        vk = np.isfinite(yk)
        nv = int(np.sum(vk))
        if nv >= min_pts:
            Bk = B_full[vk]
            yv = yk[vk]
            gram = Bk.T @ Bk + 1e-6 * np.eye(Bk.shape[1])
            coef = np.linalg.solve(gram, Bk.T @ yv)
            out[vk, k] = yv - Bk @ coef
        elif nv >= 2:
            out[vk, k] = yk[vk] - float(np.mean(yk[vk]))
    return out


def estimate_nodal_damping_and_scheffer(
    win_raw: np.ndarray,
    gamma_fallback: np.ndarray,
    diurnal_period: float | None = None,
) -> dict[str, np.ndarray]:
    """Allostatically detrended damping `gamma_hat` vs classical un-detrended Scheffer CSD."""
    _, K = win_raw.shape
    det = _detrend_window_orthogonal(win_raw, diurnal_period=diurnal_period)
    gammas = gamma_fallback.copy().astype(np.float64)
    raw_var = np.zeros(K, dtype=np.float64)
    raw_ar1 = np.zeros(K, dtype=np.float64)

    for k in range(K):
        yk = win_raw[:, k]
        vy = np.isfinite(yk)
        if int(np.sum(vy)) >= 5:
            raw_var[k] = float(np.var(yk[vy]))
        vp_raw = np.isfinite(yk[:-1]) & np.isfinite(yk[1:])
        if int(np.sum(vp_raw)) >= 5:
            a0 = yk[:-1][vp_raw] - float(np.mean(yk[:-1][vp_raw]))
            a1 = yk[1:][vp_raw] - float(np.mean(yk[1:][vp_raw]))
            den_a = float(np.sqrt(np.sum(a0 ** 2) * np.sum(a1 ** 2)))
            if den_a > 1e-10:
                raw_ar1[k] = float(np.clip(np.sum(a0 * a1) / den_a, -0.99, 0.995))

        dk = det[:, k]
        vp_det = np.isfinite(dk[:-1]) & np.isfinite(dk[1:])
        if int(np.sum(vp_det)) >= 5:
            z0 = dk[:-1][vp_det]
            z1 = dk[1:][vp_det]
            den_z = float(np.sqrt(np.sum(z0 ** 2) * np.sum(z1 ** 2)))
            if den_z > 1e-10:
                rho = float(np.clip(np.sum(z0 * z1) / den_z, 0.03, 0.995))
                gammas[k] = -float(np.log(rho))

    lv = np.log(np.maximum(raw_var, 1e-8))
    z_var = (lv - np.mean(lv)) / max(float(np.std(lv)), 1e-6)
    z_ar1 = (raw_ar1 - np.mean(raw_ar1)) / max(float(np.std(raw_ar1)), 1e-6)
    scheffer_nodal = 0.5 * z_var + 0.5 * z_ar1
    return {
        "det": det,
        "gamma_hat": gammas,
        "raw_var": raw_var,
        "raw_ar1": raw_ar1,
        "scheffer_nodal": scheffer_nodal,
    }


def allostatic_detrend_and_resilience(
    X_obs: np.ndarray,
    h_eq_init: np.ndarray,
    gamma_cal: np.ndarray,
    eta_allo: float = 0.10,
    W_ord: int = 24,
    crisis_excursion_thresh: float = 1.90,
    diurnal_template: np.ndarray | None = None,
    diurnal_period: int | None = None,
) -> dict[str, np.ndarray]:
    """Strictly causal Fast-Slow Allostatic Filter with `(1 - |g|)` baseline shield (Theorem 10)
    and exact missing-sensor (`NaN`) semigroup propagation (Theorem 8)."""
    T, K = X_obs.shape
    H_eq = np.zeros((T, K), dtype=np.float64)
    H_fast = np.zeros((T, K), dtype=np.float64)
    R_causal = np.full((T, K), np.nan, dtype=np.float64)
    Gamma_hat = np.zeros((T, K), dtype=np.float64)
    Crisis_gate = np.zeros(T, dtype=np.float64)

    b_cur = h_eq_init.copy().astype(np.float64)
    h_cur = h_eq_init.copy().astype(np.float64)
    g_cur = np.maximum(gamma_cal.copy().astype(np.float64), 1e-3)

    for t in range(T):
        if t >= 8:
            w0 = max(0, t - W_ord)
            est = estimate_nodal_damping_and_scheffer(
                X_obs[w0:t], g_cur, diurnal_period=float(diurnal_period) if diurnal_period else None
            )
            g_cur = 0.70 * g_cur + 0.30 * est["gamma_hat"]

        diurnal_off = np.zeros(K, dtype=np.float64)
        if diurnal_template is not None and diurnal_period is not None and diurnal_period > 1:
            diurnal_off = diurnal_template[t % diurnal_period]

        x_t = X_obs[t]
        valid = np.isfinite(x_t)
        expected_base = b_cur + diurnal_off

        is_crisis = False
        if np.any(valid):
            max_exc = float(np.max(np.abs(x_t[valid] - expected_base[valid])))
            is_crisis = max_exc >= crisis_excursion_thresh
        g_abs = 1.0 if is_crisis else 0.0
        Crisis_gate[t] = g_abs

        if np.any(valid):
            R_causal[t, valid] = x_t[valid] - expected_base[valid]

        decay = np.exp(-g_cur)
        h_next = b_cur + decay * (h_cur - b_cur)
        if np.any(valid):
            x_deseas = x_t[valid] - diurnal_off[valid]
            alpha_obs = 0.75 if not is_crisis else 0.90
            h_next[valid] = (1.0 - alpha_obs) * h_next[valid] + alpha_obs * x_deseas

        b_next = b_cur.copy()
        if g_abs < 0.99 and np.any(valid):
            x_deseas = x_t[valid] - diurnal_off[valid]
            b_next[valid] = b_cur[valid] + eta_allo * (x_deseas - b_cur[valid])

        H_eq[t] = b_next + diurnal_off
        H_fast[t] = h_next + diurnal_off
        Gamma_hat[t] = g_cur
        b_cur = b_next
        h_cur = h_next

    return {
        "H_eq": H_eq,
        "H_fast": H_fast,
        "R_causal": R_causal,
        "Gamma_hat": Gamma_hat,
        "Crisis_gate": Crisis_gate,
    }


def compute_csi_pio3_and_hyper_epi_pio(
    win_raw: np.ndarray,
    R_win_causal: np.ndarray,
    gamma_cal: np.ndarray,
    lags: tuple[int, ...] | list[int],
    lam3: float = 1.25,
    diurnal_period: float | None = None,
    require_slowing_gate: bool = True,
    min_valid: int = 12,
) -> dict[str, np.ndarray | float]:
    """Computes unified `CSI-PIO³` (Theorem 5), `EPI-PIO³` / `Hyper-EPI-PIO` (Theorem 11),
    and all rival baselines (`Dyadic EPI-PIO [24705650]`, `Dyadic CSI-PIO [24695324]`,
    `Scheffer Nodal CSD`, and `Un-deflated Raw Surp` [Theorem 4])."""
    est = estimate_nodal_damping_and_scheffer(win_raw, gamma_cal, diurnal_period=diurnal_period)
    use_r = (
        R_win_causal
        if int(np.sum(np.isfinite(R_win_causal))) >= int(0.5 * R_win_causal.size)
        else est["det"]
    )
    tri = masked_multi_lag_triadic_tensor(use_r, lags=lags, min_valid=min_valid)
    dyad = tri["dyad"]

    gamma_hat = est["gamma_hat"]
    rel_slow = np.maximum(0.0, 1.0 - gamma_hat / np.maximum(gamma_cal, 1e-4))
    mean_slow = float(np.max(rel_slow))  # Peak critical slowing mode across network

    # Dyadic D_E on directed off-diagonal lag tensor
    t_pk = dyad["T_peak"]
    off_diag = ~np.eye(len(gamma_cal), dtype=bool) & dyad["valid_dir"]
    vals = t_pk[off_diag]
    d_dyad = float(np.mean(np.abs(vals))) if len(vals) > 0 else 0.0
    s_tri = float(tri["s_tri_global"])

    # Theorem 5: Mutual-Clock CSI-PIO (dyadic) vs CSI-PIO³ (dyadic + lam3 * triadic)
    csi_dyad = mean_slow * d_dyad
    csi_pio3 = mean_slow * (d_dyad + lam3 * s_tri)

    nol_dyad = dyad["nol"]
    nosl3_node = tri["nosl3_node"]
    nosl3_pair = tri["nosl3_pair"]
    raw_surp_pair = tri["raw_surp_pair"]

    if require_slowing_gate:
        dyad_epi = rel_slow * np.maximum(0.0, nol_dyad) + 0.03 * (rel_slow + nol_dyad)
        epi_pio3_node = rel_slow * (np.maximum(0.0, nol_dyad) + lam3 * nosl3_node) + 0.03 * rel_slow
        # Co-root pair matrix score: geometric/product slowing of both co-roots * nosl3_pair
        K = len(gamma_cal)
        pair_epi3 = np.zeros((K, K), dtype=np.float64)
        pair_dyad = np.zeros((K, K), dtype=np.float64)
        pair_scheffer = np.zeros((K, K), dtype=np.float64)
        pair_surp = np.zeros((K, K), dtype=np.float64)
        sch_pos = est["scheffer_nodal"] - float(np.min(est["scheffer_nodal"]))
        for u1 in range(K):
            for u2 in range(u1 + 1, K):
                joint_slow = np.sqrt(max(0.0, rel_slow[u1]) * max(0.0, rel_slow[u2]))
                pair_epi3[u1, u2] = pair_epi3[u2, u1] = joint_slow * (
                    0.5 * (max(0.0, nol_dyad[u1]) + max(0.0, nol_dyad[u2])) + lam3 * nosl3_pair[u1, u2]
                ) + 0.02 * joint_slow
                pair_dyad[u1, u2] = pair_dyad[u2, u1] = 0.5 * (dyad_epi[u1] + dyad_epi[u2])
                pair_scheffer[u1, u2] = pair_scheffer[u2, u1] = 0.5 * (sch_pos[u1] + sch_pos[u2])
                pair_surp[u1, u2] = pair_surp[u2, u1] = raw_surp_pair[u1, u2]
    else:
        dyad_epi = nol_dyad
        epi_pio3_node = np.maximum(0.0, nol_dyad) + lam3 * nosl3_node
        K = len(gamma_cal)
        pair_epi3 = nosl3_pair.copy()
        pair_dyad = 0.5 * (nol_dyad[:, None] + nol_dyad[None, :])
        pair_scheffer = 0.5 * (est["scheffer_nodal"][:, None] + est["scheffer_nodal"][None, :])
        pair_surp = raw_surp_pair.copy()

    return {
        "csi_dyad": csi_dyad,
        "csi_pio3": csi_pio3,
        "d_dyad": d_dyad,
        "s_tri": s_tri,
        "epi_pio3_node": epi_pio3_node,
        "dyad_epi_node": dyad_epi,
        "scheffer_nodal": est["scheffer_nodal"],
        "raw_surp_node": tri["raw_surp_node"],
        "pair_epi3": pair_epi3,
        "pair_dyad": pair_dyad,
        "pair_scheffer": pair_scheffer,
        "pair_surp": pair_surp,
        "nosl3_pair": nosl3_pair,
        "rel_slow": rel_slow,
        "gamma_hat": gamma_hat,
        "raw_var": est["raw_var"],
        "raw_ar1": est["raw_ar1"],
    }


def fit_hypergraph_multilag_coupling_cal(
    R_cal: np.ndarray,
    horizon: int,
    dyadic_sources: list[int],
    triadic_pairs: list[tuple[int, int]],
    target_nodes: list[int],
    candidate_offsets: tuple[int, ...] = (0, 1, 2),
    ridge_dyad: float = 40.0,
    ridge_tri: float = 75.0,
) -> dict:
    """Fits BOTH Dyadic `Directed PIO-ODE` (`w_tri = 0`, 10.5281/zenodo.24705650) AND
    Unified `Hyper-EPI-PIO-ODE` (`w_dyad` + `w_tri`, Theorem 1) STRICTLY ON CALIBRATION DATA."""
    T, _ = R_cal.shape
    max_off = max(candidate_offsets)
    t_valid = np.arange(max_off, T - horizon)

    models: dict[str, dict] = {}
    for v in target_nodes:
        yv = R_cal[t_valid + horizon, v]
        ok = np.isfinite(yv) & np.isfinite(R_cal[t_valid, v])
        t_use = t_valid[ok]
        y_vec = R_cal[t_use + horizon, v]

        dyad_cols = [R_cal[t_use, v]]
        up_use = [u for u in dyadic_sources if u != v]
        for u in up_use:
            for m in candidate_offsets:
                c = R_cal[t_use - int(m), u]
                dyad_cols.append(np.where(np.isfinite(c), c, 0.0))
        Phi_dyad = np.column_stack(dyad_cols)

        tri_cols = []
        for u1, u2 in triadic_pairs:
            for m in (0, candidate_offsets[-1]) if len(candidate_offsets) > 1 else (0,):
                c1 = R_cal[t_use - int(m), u1]
                c2 = R_cal[t_use - int(m), u2]
                z1 = np.where(np.isfinite(c1), np.tanh(c1), 0.0)
                z2 = np.where(np.isfinite(c2), np.tanh(c2), 0.0)
                tri_cols.append(z1 * z2)

        Phi_hyper = np.hstack([Phi_dyad] + ([np.column_stack(tri_cols)] if tri_cols else []))

        reg_d = ridge_dyad * np.eye(Phi_dyad.shape[1])
        reg_d[0, 0] = 1.0
        w_dyad = np.linalg.solve(Phi_dyad.T @ Phi_dyad + reg_d, Phi_dyad.T @ y_vec)

        reg_h = np.diag(
            [1.0]
            + [ridge_dyad] * (Phi_dyad.shape[1] - 1)
            + [ridge_tri] * (Phi_hyper.shape[1] - Phi_dyad.shape[1])
        )
        w_hyper = np.linalg.solve(Phi_hyper.T @ Phi_hyper + reg_h, Phi_hyper.T @ y_vec)

        models[str(v)] = {
            "up_use": [int(x) for x in up_use],
            "tri_pairs": [[int(a), int(b)] for a, b in triadic_pairs],
            "offsets": [int(m) for m in candidate_offsets],
            "tri_offsets": [0, int(candidate_offsets[-1])] if len(candidate_offsets) > 1 else [0],
            "w_dyad": [float(x) for x in w_dyad],
            "w_hyper": [float(x) for x in w_hyper],
        }

    return {
        "horizon": int(horizon),
        "max_offset": int(max_off),
        "node_models": models,
    }


def predict_hypergraph_multilag_semigroup(
    H_eq: np.ndarray,
    H_fast: np.ndarray,
    Gamma_hat: np.ndarray,
    R_causal: np.ndarray,
    coupling_model: dict,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Produces strictly causal `horizon`-step ahead state forecasts across the 3-level hierarchy
    of Theorem 1 (`TriadicHypergraphPIOODE.lean`):
      1. `Yp_hyper`:  Unified Directed Triadic Hypergraph `Hyper-EPI-PIO-ODE` (`w_dyad` + `w_tri`)
      2. `Yp_dyadic`: Directed Dyadic `PIO-ODE` (`w_tri = 0`, 10.5281/zenodo.24705650)
      3. `Yp_local`:  Uncoupled Local `Allostatic PIO-ODE` (`w_dyad = 0, w_tri = 0`, 24695324)
    """
    T, _ = H_eq.shape
    hz = int(coupling_model["horizon"])
    max_off = int(coupling_model["max_offset"])
    t_eval = np.arange(max(12, max_off + 1), T - hz)

    decay_local = np.exp(-np.maximum(Gamma_hat[t_eval], 0.0) * float(hz))
    Yp_local = H_eq[t_eval] + decay_local * (H_fast[t_eval] - H_eq[t_eval])
    Yp_dyadic = Yp_local.copy()
    Yp_hyper = Yp_local.copy()

    for v_str, m_cfg in coupling_model["node_models"].items():
        v = int(v_str)
        r_loc = np.where(
            np.isfinite(R_causal[t_eval, v]),
            R_causal[t_eval, v],
            H_fast[t_eval, v] - H_eq[t_eval, v],
        )
        dyad_cols = [r_loc]
        for u in m_cfg["up_use"]:
            for m in m_cfg["offsets"]:
                c = R_causal[t_eval - int(m), int(u)]
                dyad_cols.append(np.where(np.isfinite(c), c, 0.0))
        Phi_d = np.column_stack(dyad_cols)

        tri_cols = []
        for u1, u2 in m_cfg["tri_pairs"]:
            for m in m_cfg["tri_offsets"]:
                c1 = R_causal[t_eval - int(m), int(u1)]
                c2 = R_causal[t_eval - int(m), int(u2)]
                z1 = np.where(np.isfinite(c1), np.tanh(c1), 0.0)
                z2 = np.where(np.isfinite(c2), np.tanh(c2), 0.0)
                tri_cols.append(z1 * z2)
        Phi_h = np.hstack([Phi_d] + ([np.column_stack(tri_cols)] if tri_cols else []))

        wd = np.array(m_cfg["w_dyad"], dtype=np.float64)
        wh = np.array(m_cfg["w_hyper"], dtype=np.float64)
        Yp_dyadic[:, v] = H_eq[t_eval, v] + Phi_d @ wd
        Yp_hyper[:, v] = H_eq[t_eval, v] + Phi_h @ wh

    return t_eval, Yp_hyper, Yp_dyadic, Yp_local
