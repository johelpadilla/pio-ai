from __future__ import annotations

import numpy as np

import pio_ai


def test_recd_gate_cancellation_and_pio_loss_gradient() -> None:
    # Stutter band [0.41, 0.50) exact closure
    g, _, clock = pio_ai.recd_tick_and_clock(np.array([0.60, 0.43, 0.49, -0.50]))
    assert g[0] == 1.0 and g[1] == 0.0 and g[2] == 0.0 and g[3] == -1.0
    assert abs(clock[1] - clock[2]) < 1e-12

    c_base = np.eye(4)
    c_cur = np.eye(4)
    c_cur[0, 1] = c_cur[1, 0] = 0.50
    c_cur[2, 3] = c_cur[3, 2] = -0.50
    canc = pio_ai.cancellation_decomposition(c_cur, c_base)
    assert abs(canc.delta_signed) < 1e-12
    assert abs(canc.kappa - 1.0) < 1e-12
    assert canc.d_e > 0.16

    # Finite-difference check on soft_pio_loss_and_grad
    rng = np.random.default_rng(11)
    y_hat = rng.normal(size=(14, 4))
    c_tgt = np.eye(4)
    c_tgt[0, 1] = c_tgt[1, 0] = 0.6
    loss0, grad = pio_ai.soft_pio_loss_and_grad(y_hat, c_tgt, eps=0.2)
    assert loss0 > 0.0
    eps_fd = 1e-6
    y_pert = y_hat.copy()
    y_pert[3, 1] += eps_fd
    loss1, _ = pio_ai.soft_pio_loss_and_grad(y_pert, c_tgt, eps=0.2)
    fd = (loss1 - loss0) / eps_fd
    assert abs(fd - grad[3, 1]) < 1e-4


def test_ordinal_limits_sandwich_and_c9() -> None:
    rng = np.random.default_rng(2026)
    n_ep, w = 80, 48
    pos = np.zeros((n_ep, w))
    neg = np.zeros((n_ep, w))
    for i in range(n_ep):
        e1 = rng.normal(0.0, 1.0, size=w)
        e0 = rng.normal(0.0, 1.0, size=w)
        for t in range(1, w):
            pos[i, t] = 0.88 * pos[i, t - 1] + e1[t]
            neg[i, t] = 0.40 * neg[i, t - 1] + e0[t]
        neg[i] += rng.normal(0.0, 4.0) * np.linspace(-1.0, 1.0, w)

    y = np.concatenate([np.ones(n_ep), np.zeros(n_ep)])
    x = np.vstack([pos, neg])
    auc_vdw = pio_ai.mann_whitney_auroc(y, pio_ai.vdw_lag1(x, detrend=True))
    auc_pe3 = pio_ai.mann_whitney_auroc(y, pio_ai.neg_perm_entropy(x, d=3, detrend=True))
    auc_sch_raw = pio_ai.mann_whitney_auroc(y, pio_ai.scheffer_level(x, detrend=False))
    auc_sch_det = pio_ai.mann_whitney_auroc(y, pio_ai.scheffer_level(x, detrend=True))

    assert auc_vdw > auc_pe3
    assert auc_sch_raw < 0.50
    assert auc_sch_det > 0.75

    info = pio_ai.klein_d3_fisher_efficiency(0.99)
    assert info["relative_efficiency_monotone"] < 0.01

    c9 = pio_ai.criterion_c9_diagnostic(np.array([0.0, 0.0, 0.1]), np.array([0.4, 0.5, 0.4]), sigma_cal_drift=3.0)
    assert c9["c9b_short_window_masking_active"] is True
    assert c9["c9a_prefer_ordinal_over_raw_amplitude"] is True


def test_allostatic_filter_and_popcnt3_hypergraph() -> None:
    u1 = np.array([0x0000FFFF0000FFFF], dtype=np.uint64)
    u2 = np.array([0x00FF00FF00FF00FF], dtype=np.uint64)
    v = u1 ^ u2
    cells, stats = pio_ai.bitwise_popcnt3_cube_uint64(u1, u2, v, 64)
    assert int(cells.sum()) == 64
    assert stats["I_1V"] < 1e-12 and stats["I_2V"] < 1e-12
    assert stats["S_dir"] > 0.99

    rng = np.random.default_rng(5)
    x_obs = rng.normal(size=(60, 4))
    x_obs[20:25, 1] = np.nan  # missing sensor gap
    filt = pio_ai.allostatic_detrend_and_resilience(
        x_obs,
        h_eq_init=np.zeros(4),
        gamma_cal=np.full(4, 0.35),
        W_ord=16,
    )
    assert filt["H_fast"].shape == (60, 4)
    assert np.all(np.isfinite(filt["H_fast"]))
