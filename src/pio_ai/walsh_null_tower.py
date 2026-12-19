"""
pio_ai.walsh_null_tower
Machine-Checked 6-Part Classical-Barrier & Constructive-Tau-Rescue Certificates,
RECD-Gated Parseval–Walsh Spectrometry on `(V_4 / Z_2)^3`, Connected Walsh–Ursell
Cumulants (`K12Y_int`), and Zero-RNG Analytic `G^2` Null Towers.

Formal Lean 4.14.0 Reference:
  `26_WalshParsevalAnalyticNullAndBarrierCertificate.lean` (10 theorems, 0 sorry, 0 Classical.choice)

Doctrinal Guardrail (*Summa Tau Sistemica* Tomus I–IV, Theorem 10):
  All Parseval–Walsh shares, `K12Y_int` readouts, and Zero-RNG null-tower statistics inhabit
  `TomusIV_ExportableMethod` / `PlaneA_SiliconTelemetry`. They must never be conflated with
  `TomusI_OntologicalAct`, Partial Information Decomposition (PID), or interventional causality.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Callable, Dict, Generic, Optional, Sequence, TypeVar

import numpy as np
from scipy.stats import chi2

T = TypeVar("T")


@dataclass(frozen=True)
class BarrierRescueCertificate(Generic[T]):
    """
    Executable Python mirror of `TauBarrierRescueCertificate` (Theorem 1 of
    `26_WalshParsevalAnalyticNullAndBarrierCertificate.lean`).

    Verifies across candidate objects that:
      1. `abstract_witness` outside `in_domain` satisfies `target_regime` and `classical_detects`;
      2. `blind_witness` inside `in_domain` satisfies `target_regime`, `not classical_detects`,
         and `tau_detects` (constructive Tau rescue);
      3. `healthy_witness` inside `in_domain` satisfies `not target_regime` and `not tau_detects`
         (zero false alarms);
      4. Every element of `domain_samples` inside `in_domain` satisfies universal classical
         exclusion `not (target_regime and classical_detects)` and exact bidirectional Tau
         equivalence `target_regime <-> tau_detects`.
    """

    name: str
    in_domain: Callable[[T], bool]
    target_regime: Callable[[T], bool]
    classical_detects: Callable[[T], bool]
    tau_detects: Callable[[T], bool]
    abstract_witness: T
    blind_witness: T
    healthy_witness: T
    domain_samples: Sequence[T]

    def verify(self) -> Dict[str, bool | int | str]:
        ok_abs = bool(
            self.target_regime(self.abstract_witness)
            and self.classical_detects(self.abstract_witness)
        )
        ok_blind = bool(
            self.in_domain(self.blind_witness)
            and self.target_regime(self.blind_witness)
            and (not self.classical_detects(self.blind_witness))
            and self.tau_detects(self.blind_witness)
        )
        ok_healthy = bool(
            self.in_domain(self.healthy_witness)
            and (not self.target_regime(self.healthy_witness))
            and (not self.tau_detects(self.healthy_witness))
        )

        checked = 0
        ok_univ_excl = True
        ok_tau_iff = True
        for x in [self.blind_witness, self.healthy_witness, *self.domain_samples]:
            if not self.in_domain(x):
                continue
            checked += 1
            t_x = bool(self.target_regime(x))
            c_x = bool(self.classical_detects(x))
            tau_x = bool(self.tau_detects(x))
            if t_x and c_x:
                ok_univ_excl = False
            if t_x != tau_x:
                ok_tau_iff = False

        all_ok = ok_abs and ok_blind and ok_healthy and ok_univ_excl and ok_tau_iff and checked >= 2
        return {
            "name": self.name,
            "verified": all_ok,
            "abstract_non_vacuity": ok_abs,
            "classical_blind_witness_rescued": ok_blind,
            "healthy_witness_zero_false_alarm": ok_healthy,
            "universal_classical_exclusion": ok_univ_excl,
            "constructive_tau_equivalence": ok_tau_iff,
            "domain_witnesses_checked": checked,
        }


def walsh_parseval_triad(
    u1_bits: np.ndarray,
    u2_bits: np.ndarray,
    v_bits: np.ndarray,
    recd_gate_mask: Optional[np.ndarray] = None,
) -> Dict[str, int | float | bool | str]:
    """
    Computes the exact integer Parseval–Walsh spectral energy partition and connected
    3-point Walsh–Ursell cumulant `K12Y_int` on binary triads, optionally filtered by an
    active-event `RECD` gate mask (`recd_gate_mask != 0`) to guarantee stuttering invariance
    (Theorem 9 of `26_WalshParsevalAnalyticNullAndBarrierCertificate.lean`).
    """
    b1 = (np.asarray(u1_bits) != 0).ravel().astype(np.int64)
    b2 = (np.asarray(u2_bits) != 0).ravel().astype(np.int64)
    bv = (np.asarray(v_bits) != 0).ravel().astype(np.int64)
    if not (b1.size == b2.size == bv.size) or b1.size == 0:
        raise ValueError("walsh_parseval_triad requires three equal-length non-empty binary streams.")

    if recd_gate_mask is not None:
        mask = (np.asarray(recd_gate_mask).ravel() != 0)
        if mask.size != b1.size:
            raise ValueError("recd_gate_mask length must match stream length.")
        b1, b2, bv = b1[mask], b2[mask], bv[mask]
        if b1.size == 0:
            raise ValueError("recd_gate_mask selected zero active ticks.")

    W = int(b1.size)
    c1 = int(b1.sum())
    c2 = int(b2.sum())
    cv = int(bv.sum())
    c12 = int((b1 & b2).sum())
    c1v = int((b1 & bv).sum())
    c2v = int((b2 & bv).sum())
    c12v = int((b1 & b2 & bv).sum())

    n111 = c12v
    n110 = c12 - c12v
    n101 = c1v - c12v
    n011 = c2v - c12v
    n100 = c1 - c12 - c1v + c12v
    n010 = c2 - c12 - c2v + c12v
    n001 = cv - c1v - c2v + c12v
    n000 = W - c1 - c2 - cv + c12 + c1v + c2v - c12v

    cx12 = c1 + c2 - 2 * c12
    cx1v = c1 + cv - 2 * c1v
    cx2v = c2 + cv - 2 * c2v
    cx12v = c1 + c2 + cv - 2 * c12 - 2 * c1v - 2 * c2v + 4 * c12v

    w0 = W
    w1 = W - 2 * c1
    w2 = W - 2 * c2
    wv = W - 2 * cv
    w12 = W - 2 * cx12
    w1v = W - 2 * cx1v
    w2v = W - 2 * cx2v
    w12v = W - 2 * cx12v

    e_marg = w1 * w1 + w2 * w2 + wv * wv
    e_dyad = w12 * w12 + w1v * w1v + w2v * w2v
    e_triad = w12v * w12v
    e_centered = e_marg + e_dyad + e_triad
    sum_sq = (
        n000 * n000 + n001 * n001 + n010 * n010 + n011 * n011
        + n100 * n100 + n101 * n101 + n110 * n110 + n111 * n111
    )

    if e_centered > 0:
        inv_e = 1.0 / float(e_centered)
        marg_share = float(e_marg) * inv_e
        dyad_share = float(e_dyad) * inv_e
        triad_share = float(e_triad) * inv_e
    else:
        marg_share = dyad_share = triad_share = 0.0

    delta_indep_int = (W * W) * w12v - w1 * w2 * wv
    k12v_int = (W * W) * w12v - W * (w1 * w2v + w2 * w1v + wv * w12) + 2 * (w1 * w2 * wv)

    return {
        "W": W,
        "cells": (n000, n001, n010, n011, n100, n101, n110, n111),
        "walsh": (w0, w1, w2, wv, w12, w1v, w2v, w12v),
        "energy_marginal_int": e_marg,
        "energy_dyadic_int": e_dyad,
        "energy_triadic_int": e_triad,
        "energy_centered_int": e_centered,
        "parseval_exact_match": bool(w0 * w0 + e_centered == 8 * sum_sq),
        "marginal_share": marg_share,
        "dyadic_share": dyad_share,
        "triadic_share": triad_share,
        "delta_indep_int": delta_indep_int,
        "k12v_cumulant_int": k12v_int,
        "k12v_norm": float(k12v_int) / (float(W) ** 3),
        "discourse_plane": "TomusIV_ExportableMethod",
    }


def zero_rng_triadic_null_tower(
    u1_bits: np.ndarray,
    u2_bits: np.ndarray,
    v_bits: np.ndarray,
    recd_gate_mask: Optional[np.ndarray] = None,
) -> Dict[str, int | float | bool | str]:
    """
    Zero-RNG Microsecond Analytic Null Tower over `2 x 2 x 2` triads (Theorems 6–10 of
    `26_WalshParsevalAnalyticNullAndBarrierCertificate.lean`), supporting `RECD` active-event
    stuttering gating and explicit *Summa Tau Sistemica* Tomus IV type tagging.
    """
    sp = walsh_parseval_triad(u1_bits, u2_bits, v_bits, recd_gate_mask=recd_gate_mask)
    W = int(sp["W"])
    n000, n001, n010, n011, n100, n101, n110, n111 = sp["cells"]  # type: ignore[misc]
    obs = np.array([[[n000, n001], [n010, n011]], [[n100, n101], [n110, n111]]], dtype=np.float64)

    c1 = int(obs[1, :, :].sum())
    c2 = int(obs[:, 1, :].sum())
    cv = int(obs[:, :, 1].sum())
    v_marg_int = 64 * c1 * (W - c1) * c2 * (W - c2) * cv * (W - cv)
    k12v_int = int(sp["k12v_cumulant_int"])

    if W >= 3 and v_marg_int > 0:
        z_perm = float(W - 1) * float(k12v_int) / math.sqrt(float(W - 2) * float(v_marg_int))
        p_wald = float(math.erfc(abs(z_perm) / math.sqrt(2.0)))
    else:
        z_perm = 0.0
        p_wald = 1.0

    p1 = np.array([W - c1, c1], dtype=np.float64) / float(W)
    p2 = np.array([W - c2, c2], dtype=np.float64) / float(W)
    pv = np.array([W - cv, cv], dtype=np.float64) / float(W)
    exp_indep = float(W) * p1[:, None, None] * p2[None, :, None] * pv[None, None, :]

    m_ind = (obs > 0) & (exp_indep > 1e-15)
    g2_indep = max(0.0, 2.0 * float(np.sum(obs[m_ind] * np.log(obs[m_ind] / exp_indep[m_ind])))) if np.any(m_ind) else 0.0

    m12 = obs.sum(axis=2, keepdims=True)
    m1v = obs.sum(axis=1, keepdims=True)
    m2v = obs.sum(axis=0, keepdims=True)
    est = np.full((2, 2, 2), float(W) / 8.0, dtype=np.float64)
    for _ in range(20):
        s12 = est.sum(axis=2, keepdims=True)
        est = np.where(s12 > 1e-15, est * (m12 / np.maximum(s12, 1e-15)), 0.0)
        s1v = est.sum(axis=1, keepdims=True)
        est = np.where(s1v > 1e-15, est * (m1v / np.maximum(s1v, 1e-15)), 0.0)
        s2v = est.sum(axis=0, keepdims=True)
        est = np.where(s2v > 1e-15, est * (m2v / np.maximum(s2v, 1e-15)), 0.0)

    m_tri = (obs > 0) & (est > 1e-15)
    g2_triad = max(0.0, 2.0 * float(np.sum(obs[m_tri] * np.log(obs[m_tri] / est[m_tri])))) if np.any(m_tri) else 0.0
    g2_dyad = max(0.0, g2_indep - g2_triad)

    return {
        "W": W,
        "k12v_cumulant_int": k12v_int,
        "k12v_norm": float(sp["k12v_norm"]),
        "triadic_share": float(sp["triadic_share"]),
        "dyadic_share": float(sp["dyadic_share"]),
        "marginal_share": float(sp["marginal_share"]),
        "z_perm_triad": z_perm,
        "p_wald_triad": p_wald,
        "g2_indep_df4": g2_indep,
        "p_g2_indep": float(chi2.sf(g2_indep, df=4)),
        "g2_dyad_df3": g2_dyad,
        "p_g2_dyad": float(chi2.sf(g2_dyad, df=3)),
        "g2_triad_df1": g2_triad,
        "p_g2_triad": float(chi2.sf(g2_triad, df=1)),
        "zero_rng": True,
        "discourse_plane": "TomusIV_ExportableMethod",
    }
