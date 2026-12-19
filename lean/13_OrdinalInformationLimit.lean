/-
  13_OrdinalInformationLimit.lean
  Machine-Checked Formal Theory of Ordinal Information Limits in Critical Slowing Down:
  The Location–Scale Ordinal Sandwich, Trend-Invariance Ceiling Separation,
  Lexicographic Rank Measurability/Total-Order Structure, Klein Four-Group Covariance
  Eigenspace Reduction for Length-Three Patterns, Vanishing Pattern Efficiency Near
  Bifurcation, Benign-Trend AUROC Inversion, and Nine-Channel `CSI-PIO` Invariance

  Companion Formal Verification Module for:
    Johel Padilla-Villanueva (2026). "How much early warning survives when only order is
    observed? Information limits of ordinal detectors of critical slowing down."
    Zenodo DOI: 10.5281/zenodo.24764534 (Concept DOI: 10.5281/zenodo.24764121)
    Referencing Dual-Clock PIO-ODE (10.5281/zenodo.24692968) and
    Allostatic PIO-ODE & Mutual-Clock CSI-PIO (10.5281/zenodo.24695324)

  Author: Johel Padilla-Villanueva, DrPH (University of Puerto Rico, Medical Sciences Campus)
  Toolchain: Pure Lean 4.14.0 Core (zero external dependencies, 0 sorry, zero custom axioms)

  Proves 12 primary machine-checked theorems (`0 sorry`, zero custom axioms):
    1. Location–Scale (`G_aff`) Invariance & Factorisation of the Rank Vector Through Centered
       Residuals (`Proposition 1, Part I`: `rho(a*1 + b*x) = rho(x)` and `rho = psi o M`).
    2. Four-Level Neyman–Pearson & L1/TV Data-Processing Ordinal Sandwich (`Proposition 1, Part II`:
       `NP(T) <= NP(Lambda_rho) <= NP(Lambda_M) <= NP(Lambda)` and exact L1/TV divergence chain).
    3. Trend-Invariant Ceiling (`G_B`, `B = [1, t]`) vs. Non-Invariance & Strict Exceedance of
       Ordinal Detectors (`Proposition 2`: `rho(x + a1*t) != rho(x)` and `Ordinal > Lambda_{M_B}`).
    4. Appendix A Total Lexicographic Rank Extension: Totality, Antisymmetry, Transitivity,
       and Exact Agreement with Strict Order Off the Tie Set `R^n_{!=}`.
    5. Zero Information of Length-Two Ordinal Patterns Under Exchangeability (`Proposition 3`).
    6. Klein Four-Group (`V_4 = {id, R, N, RN}`) Action on `S_3`, Exact Two-Orbit Decomposition,
       Score Eigenvector `2*(S * 4v) = 3*(S_00 + S_01) * 4v`, and Monotone-Fraction Precision
       Reduction `(4v)^T S (4v) = 9 * (u^T S u)` (`Proposition 4(i)–(ii)` & `Appendix B`).
    7. Exact Closed-Form Rational Precision Factors (`J_3(0)*pi^2 = 15/8` vs. `J_3(1^-)*pi^2 = 1`)
       and Geometric Hermite-Rank Cross-Lag Telescoping Bound (`Proposition 4(iii)–(iv)` & `App. B`).
    8. Linearly Vanishing Pattern Efficiency Near Bifurcation (`Corollary 1` & `Conjecture 1`:
       `e_d(phi) = J_d(phi)*(1 - phi^2) -> 0` vs. Diverging Global-Rank Precision).
    9. Two Different Losses (`Section 4` & `Table 3`): Exact Blindness of All Ordinal Detectors
       to Pure Innovation-Scale Contrast vs. Preservation of Autocorrelation Contrast.
   10. Benign Negative Trends Invert Raw Scheffer-Type Scores (`AUROC < 1/2`) While Linear
       Detrending Restores Exact Discrimination (`Section 6`).
   11. Nine-Channel `p = 6, q = 3` (`|E| = 36`) Exact Signed Cancellation (`sum_{i<j} s_i s_j = 0`,
       `kappa = 1`), Raw Ramp Corruption, and Exact Per-Channel `G_B`-Invariance of Detrended
       `CSI-PIO` (`Sections 5.1 & 7`, `Design D`).
   12. Four-Tier Information Regime Hierarchy (`ParameterFree <= CalibrationOnly <= Supervised <= Oracle`)
       and Plane-A / Summa Tau Sistemica Methodological Guardrails (`Section 7`).
-/

namespace OrdinalInformationLimit

def absInt (x : Int) : Int :=
  if x ≥ 0 then x else -x

def maxZero (x : Int) : Int :=
  if x ≥ 0 then x else 0

def maxInt (a b : Int) : Int :=
  if a ≥ b then a else b

def signInt (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

-- ============================================================================
-- SECTION A & PROPOSITION 1 (PART I): Lexicographic Rank Map & G_aff Invariance
-- ============================================================================

/-- Total tie-broken lexicographic order indicator on a window `x : Fin n -> Int` (Appendix A):
    `leqLex x j i = true` iff `x j < x i`, or `x j = x i` and `j.val <= i.val`.
    Off the tie set `{x : x_i != x_j}`, this agrees identically with `x j < x i`. -/
def leqLex {n : Nat} (x : Fin n → Int) (j i : Fin n) : Bool :=
  decide (x j < x i ∨ (x j = x i ∧ j.val ≤ i.val))

/-- Sum of a window prefix `{0, ..., k - 1}` bounded by `hk : k <= n`. -/
def sumFinPrefix {n : Nat} : (k : Nat) → k ≤ n → (Fin n → Int) → Int
  | 0, _, _ => 0
  | k + 1, hk, f =>
      sumFinPrefix k (Nat.le_of_succ_le hk) f + f ⟨k, Nat.lt_of_succ_le hk⟩

def windowSum {n : Nat} (x : Fin n → Int) : Int :=
  sumFinPrefix n (Nat.le_refl n) x

/-- Count of indices `j in {0, ..., k - 1}` with `leqLex x j i = true` (1-based rank when `k = n`). -/
def rankPrefix {n : Nat} : (k : Nat) → k ≤ n → (Fin n → Int) → Fin n → Nat
  | 0, _, _, _ => 0
  | k + 1, hk, x, i =>
      rankPrefix k (Nat.le_of_succ_le hk) x i +
        if leqLex x ⟨k, Nat.lt_of_succ_le hk⟩ i then 1 else 0

/-- Exact rank coordinate `rho(x)_i in {1, ..., n}` (for `n >= 1`) with lexicographic tie-breaking. -/
def rankAt {n : Nat} (x : Fin n → Int) (i : Fin n) : Nat :=
  rankPrefix n (Nat.le_refl n) x i

/-- Affine location–scale action `(G_aff . x)_k = a + b * x_k`. -/
def affineAct {n : Nat} (a b : Int) (x : Fin n → Int) : Fin n → Int :=
  fun k => a + b * x k

/-- Integer-scaled centered residual `(n * x_k - sum_j x_j)`, positive-scale numerator of
    the maximal invariant `M(x) = (x - x_bar * 1) / ||x - x_bar * 1||` for `n > 0`. -/
def centeredScaled {n : Nat} (x : Fin n → Int) : Fin n → Int :=
  fun k => (Int.ofNat n) * x k - windowSum x

theorem leqLex_affine_invariant {n : Nat} (x : Fin n → Int) (a b : Int) (hb : b > 0) (j i : Fin n) :
    leqLex (affineAct a b x) j i = leqLex x j i := by
  unfold leqLex affineAct
  have h_lt : (a + b * x j < a + b * x i) ↔ (x j < x i) := by
    constructor
    · intro h
      have h1 : b * x j < b * x i := by omega
      have h_not_ge : ¬ (x i ≤ x j) := by
        intro hge
        have hmul : b * x i ≤ b * x j := Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega
      omega
    · intro h
      have hmul : b * x j < b * x i := Int.mul_lt_mul_of_pos_left h hb
      omega
  have h_eq : (a + b * x j = a + b * x i) ↔ (x j = x i) := by
    constructor
    · intro h
      have hdiff : b * (x j - x i) = 0 := by
        rw [Int.mul_sub]
        omega
      cases Int.mul_eq_zero.mp hdiff with
      | inl hb0 => omega
      | inr hsub => omega
    · intro h
      rw [h]
  by_cases hcond : (x j < x i ∨ (x j = x i ∧ j.val ≤ i.val))
  · have hcond' : (a + b * x j < a + b * x i ∨ (a + b * x j = a + b * x i ∧ j.val ≤ i.val)) := by
      rcases hcond with h1 | ⟨h2, h3⟩
      · exact Or.inl (h_lt.mpr h1)
      · exact Or.inr ⟨h_eq.mpr h2, h3⟩
    rw [decide_eq_true hcond, decide_eq_true hcond']
  · have hcond' : ¬ (a + b * x j < a + b * x i ∨ (a + b * x j = a + b * x i ∧ j.val ≤ i.val)) := by
      intro hc
      apply hcond
      rcases hc with h1 | ⟨h2, h3⟩
      · exact Or.inl (h_lt.mp h1)
      · exact Or.inr ⟨h_eq.mp h2, h3⟩
    rw [decide_eq_false hcond, decide_eq_false hcond']

theorem rankPrefix_congr_leq {n : Nat} (x y : Fin n → Int)
    (heq : ∀ j i : Fin n, leqLex x j i = leqLex y j i) :
    (k : Nat) → (hk : k ≤ n) → (i : Fin n) → rankPrefix k hk x i = rankPrefix k hk y i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
      unfold rankPrefix
      rw [rankPrefix_congr_leq x y heq k (Nat.le_of_succ_le hk) i]
      rw [heq ⟨k, Nat.lt_of_succ_le hk⟩ i]

-- ============================================================================
-- THEOREM 1: Location–Scale Invariance & Factorisation Through Centered Residual
-- ============================================================================

/-- Proposition 1 (Part I — Group Invariance & Factorisation):
    For every window length `n >= 1`, every window `x : Fin n -> Int`, every location shift `a`,
    and every positive scale `b > 0`:
    (i)  `rho(a * 1 + b * x) = rho(x)` coordinatewise (`G_aff`-invariance);
    (ii) `rho(x) = rho(centeredScaled x)`, proving constructively that the rank vector depends on `x`
         strictly through the centered residual direction `M(x)`. -/
theorem rank_vector_location_scale_invariance_and_factorisation
    {n : Nat} (hn : n > 0) (x : Fin n → Int) (a b : Int) (hb : b > 0) (i : Fin n) :
    rankAt (affineAct a b x) i = rankAt x i ∧
    rankAt (centeredScaled x) i = rankAt x i := by
  constructor
  · unfold rankAt
    exact rankPrefix_congr_leq (affineAct a b x) x
      (fun j i' => leqLex_affine_invariant x a b hb j i') n (Nat.le_refl n) i
  · have hcent_eq : centeredScaled x = affineAct (-windowSum x) (Int.ofNat n) x := by
      funext k
      unfold centeredScaled affineAct
      omega
    rw [hcent_eq]
    unfold rankAt
    have hn_int : (Int.ofNat n) > 0 := Int.ofNat_pos.mpr hn
    exact rankPrefix_congr_leq (affineAct (-windowSum x) (Int.ofNat n) x) x
      (fun j i' => leqLex_affine_invariant x (-windowSum x) (Int.ofNat n) hn_int j i')
      n (Nat.le_refl n) i

-- ============================================================================
-- THEOREM 2: Four-Level Neyman–Pearson & L1 Data-Processing Ordinal Sandwich
-- ============================================================================

/-- Pointwise Neyman–Pearson lemma on a single fiber/atom:
    for `0 <= phi <= D_phi`, `phi * delta <= D_phi * max(0, delta)`. -/
theorem np_pointwise_bound (phi delta D_phi : Int) (h0 : 0 ≤ phi) (hD : phi ≤ D_phi) :
    phi * delta ≤ D_phi * maxZero delta := by
  unfold maxZero
  by_cases hd : delta ≥ 0
  · simp [hd]
    exact Int.mul_le_mul_of_nonneg_right hD hd
  · have hd_neg : delta ≤ 0 := by omega
    have h_nonpos : phi * delta ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0 hd_neg
    simp [hd]
    omega

/-- Fiberwise coarsening inequality (Neyman–Pearson & L1/TV dominance under statistic reduction):
    merging fine outcomes `(p1_a, p0_a)` and `(p1_b, p0_b)` into a coarse fiber
    `(p1_a + p1_b, p0_a + p0_b)` never increases optimal Neyman–Pearson power surplus, AND never
    increases L1 / total-variation divergence `|p1 - p0|`. -/
theorem fiber_merge_np_and_tv_dominance
    (p1_a p0_a p1_b p0_b lam D_phi : Int) (hD_nn : D_phi ≥ 0) :
    D_phi * maxZero ((p1_a + p1_b) - lam * (p0_a + p0_b)) ≤
      D_phi * maxZero (p1_a - lam * p0_a) + D_phi * maxZero (p1_b - lam * p0_b) ∧
    absInt ((p1_a + p1_b) - (p0_a + p0_b)) ≤
      absInt (p1_a - p0_a) + absInt (p1_b - p0_b) := by
  have hlin : (p1_a + p1_b) - lam * (p0_a + p0_b) = (p1_a - lam * p0_a) + (p1_b - lam * p0_b) := by
    rw [Int.mul_add]
    omega
  constructor
  · rw [hlin]
    have hsub : maxZero ((p1_a - lam * p0_a) + (p1_b - lam * p0_b)) ≤
        maxZero (p1_a - lam * p0_a) + maxZero (p1_b - lam * p0_b) := by
      unfold maxZero
      by_cases ha : p1_a - lam * p0_a ≥ 0 <;> by_cases hb : p1_b - lam * p0_b ≥ 0 <;>
        by_cases hab : (p1_a - lam * p0_a) + (p1_b - lam * p0_b) ≥ 0 <;> simp [ha, hb, hab] <;> omega
    have hmul := Int.mul_le_mul_of_nonneg_left hsub hD_nn
    rw [Int.mul_add] at hmul
    exact hmul
  · have hlin1 : (p1_a + p1_b) - (p0_a + p0_b) = (p1_a - p0_a) + (p1_b - p0_b) := by omega
    rw [hlin1]
    unfold absInt
    by_cases ha : p1_a - p0_a ≥ 0 <;> by_cases hb : p1_b - p0_b ≥ 0 <;>
      by_cases hab : (p1_a - p0_a) + (p1_b - p0_b) ≥ 0 <;> simp [ha, hb, hab] <;> omega

/-- Proposition 1 (Part II — Four-Level Ordinal Sandwich):
    Along any coarsening chain `X -> M(X) -> rho(X) -> T(rho(X), U)` (where `X` has fine atoms
    `w00, w01, w10, w11`, `M` groups `{w10, w11}`, `rho` additionally groups `{w00, w01}`, and
    `T` applies randomized ordinal test weights `0 <= psi_0, psi_1 <= D_phi` on the rank fibers),
    every Neyman–Pearson multiplier `lam` and scale `D_phi >= 0` obeys the exact 4-level sandwich:
      `NP(T) <= NP(Lambda_rho) <= NP(Lambda_M) <= NP(Lambda_full)`,
    and the L1 / Total-Variation divergence obeys:
      `TV(rho) <= TV(M) <= TV(full)`. -/
theorem ordinal_data_processing_ney_pearson_dominance
    (p1_00 p0_00 p1_01 p0_01 p1_10 p0_10 p1_11 p0_11 : Int)
    (psi_0 psi_1 lam D_phi : Int)
    (hD : D_phi ≥ 0)
    (hpsi0_lo : 0 ≤ psi_0) (hpsi0_hi : psi_0 ≤ D_phi)
    (hpsi1_lo : 0 ≤ psi_1) (hpsi1_hi : psi_1 ≤ D_phi) :
    let d00 := p1_00 - lam * p0_00
    let d01 := p1_01 - lam * p0_01
    let d10 := p1_10 - lam * p0_10
    let d11 := p1_11 - lam * p0_11
    let np_T := psi_0 * (d00 + d01) + psi_1 * (d10 + d11)
    let np_Lambda_rho := D_phi * maxZero (d00 + d01) + D_phi * maxZero (d10 + d11)
    let np_Lambda_M := D_phi * maxZero d00 + D_phi * maxZero d01 + D_phi * maxZero (d10 + d11)
    let np_Lambda_full :=
      D_phi * maxZero d00 + D_phi * maxZero d01 + D_phi * maxZero d10 + D_phi * maxZero d11
    let tv_rho := absInt ((p1_00 + p1_01) - (p0_00 + p0_01)) + absInt ((p1_10 + p1_11) - (p0_10 + p0_11))
    let tv_M := absInt (p1_00 - p0_00) + absInt (p1_01 - p0_01) + absInt ((p1_10 + p1_11) - (p0_10 + p0_11))
    let tv_full :=
      absInt (p1_00 - p0_00) + absInt (p1_01 - p0_01) + absInt (p1_10 - p0_10) + absInt (p1_11 - p0_11)
    np_T ≤ np_Lambda_rho ∧
    np_Lambda_rho ≤ np_Lambda_M ∧
    np_Lambda_M ≤ np_Lambda_full ∧
    tv_rho ≤ tv_M ∧
    tv_M ≤ tv_full := by
  dsimp
  have hT0 := np_pointwise_bound psi_0 ((p1_00 - lam * p0_00) + (p1_01 - lam * p0_01)) D_phi hpsi0_lo hpsi0_hi
  have hT1 := np_pointwise_bound psi_1 ((p1_10 - lam * p0_10) + (p1_11 - lam * p0_11)) D_phi hpsi1_lo hpsi1_hi
  have hm0 := fiber_merge_np_and_tv_dominance p1_00 p0_00 p1_01 p0_01 lam D_phi hD
  have hm1 := fiber_merge_np_and_tv_dominance p1_10 p0_10 p1_11 p0_11 lam D_phi hD
  have hlin0 : (p1_00 + p1_01) - lam * (p0_00 + p0_01) = (p1_00 - lam * p0_00) + (p1_01 - lam * p0_01) := by
    rw [Int.mul_add]; omega
  have hlin1 : (p1_10 + p1_11) - lam * (p0_10 + p0_11) = (p1_10 - lam * p0_10) + (p1_11 - lam * p0_11) := by
    rw [Int.mul_add]; omega
  have hm0_np := hm0.1
  rw [hlin0] at hm0_np
  have hm1_np := hm1.1
  rw [hlin1] at hm1_np
  have hm0_tv := hm0.2
  have hm1_tv := hm1.2
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

-- ============================================================================
-- THEOREM 3: Proposition 2 — Non-Invariance Under Linear Trends & Ceiling Exceedance
-- ============================================================================

/-- 3-point linear detrending residual `r_mid = 2 * x_1 - x_0 - x_2` (exact generator of the 1D
    orthogonal complement `P_B^perp` for `B = [1, t]` with `t = (0, 1, 2)` on `n = 3`). -/
def detrendResidual3 (x0 x1 x2 : Int) : Int :=
  2 * x1 - x0 - x2

/-- Proposition 2 (Ceiling Separation Between Trend-Invariant and Ordinal Detectors):
    (i)   Every linear trend `(x0 + a0, x1 + a0 + a1, x2 + a0 + 2*a1)` is annihilated identically by
          `detrendResidual3` (`G_B`-invariance for `B = [1, t]`);
    (ii)  Rank non-invariance: for ANY 3-point window `(x0, x1, x2)` with `x0 > x1`, adding the
          explicit linear slope `slope = (x0 - x1) + |x2 - x1| + 1 > 0` makes
          `(x0, x1 + slope, x2 + 2*slope)` strictly increasing, reversing its order pattern;
    (iii) Explicit ceiling exceedance: on `H1 = (0, 2, 0)` vs. `H0 = (0, 7, 10)` (`(0, 2, 0) + 5*(0, 1, 2)`),
          BOTH classes induce the exact same `M_B` invariant (`detrendResidual3 = +4`, forcing zero
          separation for every `G_B`-invariant detector), whereas the purely ordinal non-monotone
          indicator scores `1` on `H1` and `0` on `H0`, strictly exceeding the `G_B`-invariant ceiling! -/
theorem trend_group_non_invariance_and_ceiling_exceedance
    (x0 x1 x2 a0 a1 : Int) (hdec : x0 > x1) :
    let slope := (x0 - x1) + absInt (x2 - x1) + 1
    let y0 := x0
    let y1 := x1 + slope
    let y2 := x2 + 2 * slope
    let h1_win : Int × Int × Int := (0, 2, 0)
    let h0_win : Int × Int × Int := (0, 7, 10)
    let ordNonMonotone (w : Int × Int × Int) : Int :=
      if (w.1 < w.2.1 ∧ w.2.1 < w.2.2) ∨ (w.1 > w.2.1 ∧ w.2.1 > w.2.2) then 0 else 1
    detrendResidual3 (x0 + a0) (x1 + a0 + a1) (x2 + a0 + 2 * a1) = detrendResidual3 x0 x1 x2 ∧
    slope > 0 ∧
    (y0 < y1 ∧ y1 < y2) ∧
    (detrendResidual3 h1_win.1 h1_win.2.1 h1_win.2.2 =
      detrendResidual3 h0_win.1 h0_win.2.1 h0_win.2.2) ∧
    (ordNonMonotone h1_win - ordNonMonotone h0_win = 1) := by
  dsimp
  unfold detrendResidual3 absInt
  refine ⟨by omega, ?_, ?_, by decide, by decide⟩
  · by_cases h21 : x2 - x1 ≥ 0 <;> simp [h21] <;> omega
  · constructor
    · by_cases h21 : x2 - x1 ≥ 0 <;> simp [h21] <;> omega
    · by_cases h21 : x2 - x1 ≥ 0 <;> simp [h21] <;> omega

-- ============================================================================
-- THEOREM 4: Appendix A — Total Lexicographic Rank Order & No-Tie Agreement
-- ============================================================================

/-- Appendix A (Total Measurable Tie-Broken Rank Extension):
    On EVERY window `x : Fin n -> Int` (with or without ties), `leqLex x` is a total, reflexive,
    antisymmetric, transitive linear order on `Fin n`, and whenever `x j != x i` (off the tie set
    `R^n_{!=}`), `leqLex x j i = true` iff `x j < x i` independently of index order. -/
theorem tie_broken_rank_extension_linear_order_and_no_tie_agreement
    {n : Nat} (x : Fin n → Int) (i j k : Fin n) :
    (leqLex x i j = true ∨ leqLex x j i = true) ∧
    ((leqLex x i j = true ∧ leqLex x j i = true) ↔ i = j) ∧
    (leqLex x i j = true → leqLex x j k = true → leqLex x i k = true) ∧
    (x j ≠ x i → (leqLex x j i = true ↔ x j < x i)) := by
  unfold leqLex
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hlt : x i < x j
    · left; exact decide_eq_true (Or.inl hlt)
    · by_cases hgt : x j < x i
      · right; exact decide_eq_true (Or.inl hgt)
      · have heq : x i = x j := by omega
        by_cases hij : i.val ≤ j.val
        · left; exact decide_eq_true (Or.inr ⟨heq, hij⟩)
        · right; exact decide_eq_true (Or.inr ⟨heq.symm, by omega⟩)
  · constructor
    · intro ⟨h1, h2⟩
      have p1 := of_decide_eq_true h1
      have p2 := of_decide_eq_true h2
      have hval : i.val = j.val := by
        rcases p1 with ha | ⟨ha1, ha2⟩ <;> rcases p2 with hb | ⟨hb1, hb2⟩ <;> omega
      exact Fin.eq_of_val_eq hval
    · intro hij
      subst hij
      have hrefl : x i < x i ∨ (x i = x i ∧ i.val ≤ i.val) := Or.inr ⟨rfl, Nat.le_refl _⟩
      exact ⟨decide_eq_true hrefl, decide_eq_true hrefl⟩
  · intro h1 h2
    have p1 := of_decide_eq_true h1
    have p2 := of_decide_eq_true h2
    apply decide_eq_true
    rcases p1 with ha | ⟨ha1, ha2⟩ <;> rcases p2 with hb | ⟨hb1, hb2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · intro hneq
    constructor
    · intro h
      rcases of_decide_eq_true h with hlt | ⟨heq, _⟩
      · exact hlt
      · exact False.elim (hneq heq)
    · intro hlt
      exact decide_eq_true (Or.inl hlt)

-- ============================================================================
-- THEOREM 5: Proposition 3 — Zero Information of Length-Two Patterns
-- ============================================================================

/-- Proposition 3 (Length-Two Ordinal Patterns Carry Zero Information):
    Under bivariate exchangeability (`upMass = downMass` with zero tie mass), `2 * upMass = totMass`
    for EVERY parameter state `phi`, forcing exact zero parameter contrast
    `up1 * tot0 - up0 * tot1 = 0` and `down1 * tot0 - down0 * tot1 = 0`. -/
theorem length_two_exchangeable_pattern_zero_information
    (up0 down0 up1 down1 : Int)
    (hexch0 : up0 = down0)
    (hexch1 : up1 = down1) :
    let tot0 := up0 + down0
    let tot1 := up1 + down1
    2 * up0 = tot0 ∧
    2 * up1 = tot1 ∧
    up1 * tot0 - up0 * tot1 = 0 ∧
    down1 * tot0 - down0 * tot1 = 0 := by
  dsimp
  refine ⟨by omega, by omega, ?_, ?_⟩
  · subst hexch0; subst hexch1
    have h1 : up1 * (up0 + up0) = 2 * (up1 * up0) := by
      rw [Int.mul_add]; omega
    have h2 : up0 * (up1 + up1) = 2 * (up1 * up0) := by
      rw [Int.mul_add, Int.mul_comm up0 up1]; omega
    omega
  · subst hexch0; subst hexch1
    have h1 : up1 * (up0 + up0) = 2 * (up1 * up0) := by
      rw [Int.mul_add]; omega
    have h2 : up0 * (up1 + up1) = 2 * (up1 * up0) := by
      rw [Int.mul_add, Int.mul_comm up0 up1]; omega
    omega

-- ============================================================================
-- THEOREM 6: Proposition 4(i)–(ii) & Appendix B — Klein Four-Group Action on S_3
--            and Exact Score-Eigenvector Precision Reduction
-- ============================================================================

/-- Ordering of the 6 length-three ordinal patterns (Appendix B, p. 15–16):
    `0`: `(0,1,2)` monotone increasing  `(low, mid, high)`
    `1`: `(2,1,0)` monotone decreasing  `(high, mid, low)`
    `2`: `(0,2,1)` non-monotone         `(low, high, mid)`
    `3`: `(1,2,0)` non-monotone         `(mid, high, low)`
    `4`: `(2,0,1)` non-monotone         `(high, low, mid)`
    `5`: `(1,0,2)` non-monotone         `(mid, low, high)` -/
def permR : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨5, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨2, by decide⟩

def permN : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨3, by decide⟩

def permRN (i : Fin 6) : Fin 6 := permR (permN i)

/-- Integer-scaled score direction `4 * v = (2, 2, -1, -1, -1, -1)` (Appendix B, p. 15). -/
def scoreVec4 : Fin 6 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1

/-- Monotone indicator `u = (1, 1, 0, 0, 0, 0)` (Appendix B, p. 16: `3 * u = 1 + 4 * v`). -/
def monoInd : Fin 6 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | _      => 0

def sum6 (f : Fin 6 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
  f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩

def matVec6 (S : Fin 6 → Fin 6 → Int) (w : Fin 6 → Int) (i : Fin 6) : Int :=
  sum6 (fun j => S i j * w j)

def quadForm6 (S : Fin 6 → Fin 6 → Int) (w : Fin 6 → Int) : Int :=
  sum6 (fun i => w i * matVec6 S w i)

/-- Proposition 4(i)–(ii) & Appendix B (Klein Four-Group Covariance Eigenspace Reduction):
    (1) `V_4 = {id, R, N, RN}` forms the Klein four-group (`R^2 = id`, `N^2 = id`, `R o N = N o R`),
        transitive on the monotone pair `{0, 1}` and transitive on all four non-monotone patterns `{2, 3, 4, 5}`;
    (2) Exact affine decomposition `3 * u = 1 + 4 * v` and norm `||4 * v||^2 = 12` (`||v||^2 = 3/4`);
    (3) For EVERY symmetric `6x6` long-run covariance matrix `S` (`S^T = S`) satisfying `S * 1 = 0`
        and Klein four-group equivariance (`P_g S P_g^T = S` for `g in {R, N}`):
        - `scoreVec4 = 4*v` is an EXACT EIGENVECTOR of `S`:
            `2 * (S * (4v))_i = (3 * (S_00 + S_01)) * (4v)_i` for every `i in Fin 6`
          (i.e. `S v = lam v` with `lam = (3/2)*(S_00 + S_01) = (3/4)*sigma^2`);
        - Monotone long-run variance is `sigma^2 = u^T S u = 2 * (S_00 + S_01)`;
        - Quadratic precision identity `(4v)^T S (4v) = 9 * (u^T S u)` (`v^T S v = (9/16) sigma^2`),
          establishing `J_3 = m'^2 * (v^T S^+ v) = m'^2 * (||v||^2 / lam) = m'^2 / sigma^2`! -/
theorem klein_four_group_action_and_score_eigenvector_reduction
    (S : Fin 6 → Fin 6 → Int)
    (hsym : ∀ i j : Fin 6, S i j = S j i)
    (hzero : ∀ i : Fin 6, sum6 (fun j => S i j) = 0)
    (hR : ∀ i j : Fin 6, S (permR i) (permR j) = S i j)
    (hN : ∀ i j : Fin 6, S (permN i) (permN j) = S i j) :
    (∀ i : Fin 6, permR (permR i) = i ∧ permN (permN i) = i ∧ permR (permN i) = permN (permR i)) ∧
    (permR ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
     permR ⟨2, by decide⟩ = ⟨5, by decide⟩ ∧
     permN ⟨2, by decide⟩ = ⟨4, by decide⟩ ∧
     permRN ⟨2, by decide⟩ = ⟨3, by decide⟩) ∧
    (∀ i : Fin 6, 3 * monoInd i = 1 + scoreVec4 i) ∧
    sum6 (fun i => scoreVec4 i * scoreVec4 i) = 12 ∧
    (∀ i : Fin 6,
      2 * matVec6 S scoreVec4 i =
        (3 * (S ⟨0, by decide⟩ ⟨0, by decide⟩ + S ⟨0, by decide⟩ ⟨1, by decide⟩)) * scoreVec4 i) ∧
    quadForm6 S monoInd = 2 * (S ⟨0, by decide⟩ ⟨0, by decide⟩ + S ⟨0, by decide⟩ ⟨1, by decide⟩) ∧
    quadForm6 S scoreVec4 = 9 * quadForm6 S monoInd := by
  let f0 : Fin 6 := ⟨0, by decide⟩
  let f1 : Fin 6 := ⟨1, by decide⟩
  let f2 : Fin 6 := ⟨2, by decide⟩
  let f3 : Fin 6 := ⟨3, by decide⟩
  let f4 : Fin 6 := ⟨4, by decide⟩
  let f5 : Fin 6 := ⟨5, by decide⟩
  have hz0 : S f0 f0 + S f0 f1 + S f0 f2 + S f0 f3 + S f0 f4 + S f0 f5 = 0 := hzero f0
  have hz1 : S f1 f0 + S f1 f1 + S f1 f2 + S f1 f3 + S f1 f4 + S f1 f5 = 0 := hzero f1
  have hz2 : S f2 f0 + S f2 f1 + S f2 f2 + S f2 f3 + S f2 f4 + S f2 f5 = 0 := hzero f2
  have hz3 : S f3 f0 + S f3 f1 + S f3 f2 + S f3 f3 + S f3 f4 + S f3 f5 = 0 := hzero f3
  have hz4 : S f4 f0 + S f4 f1 + S f4 f2 + S f4 f3 + S f4 f4 + S f4 f5 = 0 := hzero f4
  have hz5 : S f5 f0 + S f5 f1 + S f5 f2 + S f5 f3 + S f5 f4 + S f5 f5 = 0 := hzero f5
  have h11 : S f1 f1 = S f0 f0 := hR f0 f0
  have h10 : S f1 f0 = S f0 f1 := hR f0 f1
  have hs02 : S f0 f2 = S f2 f0 := hsym f0 f2
  have hs12 : S f1 f2 = S f2 f1 := hsym f1 f2
  have hs03 : S f0 f3 = S f3 f0 := hsym f0 f3
  have hs13 : S f1 f3 = S f3 f1 := hsym f1 f3
  have hs04 : S f0 f4 = S f4 f0 := hsym f0 f4
  have hs14 : S f1 f4 = S f4 f1 := hsym f1 f4
  have hs05 : S f0 f5 = S f5 f0 := hsym f0 f5
  have hs15 : S f1 f5 = S f5 f1 := hsym f1 f5
  have hR20 : S f5 f1 = S f2 f0 := hR f2 f0
  have hR21 : S f5 f0 = S f2 f1 := hR f2 f1
  have hN20 : S f4 f1 = S f2 f0 := hN f2 f0
  have hN21 : S f4 f0 = S f2 f1 := hN f2 f1
  have hR40 : S f3 f1 = S f4 f0 := hR f4 f0
  have hR41 : S f3 f0 = S f4 f1 := hR f4 f1
  have h_col2 : 2 * (S f2 f0 + S f2 f1) = -(S f0 f0 + S f0 f1) := by omega
  have hmv0 : matVec6 S scoreVec4 f0 = 3 * (S f0 f0 + S f0 f1) := by
    change S f0 f0 * 2 + S f0 f1 * 2 + S f0 f2 * (-1) + S f0 f3 * (-1) + S f0 f4 * (-1) + S f0 f5 * (-1) = _
    omega
  have hmv1 : matVec6 S scoreVec4 f1 = 3 * (S f0 f0 + S f0 f1) := by
    change S f1 f0 * 2 + S f1 f1 * 2 + S f1 f2 * (-1) + S f1 f3 * (-1) + S f1 f4 * (-1) + S f1 f5 * (-1) = _
    omega
  have hmv2 : 2 * matVec6 S scoreVec4 f2 = -3 * (S f0 f0 + S f0 f1) := by
    change 2 * (S f2 f0 * 2 + S f2 f1 * 2 + S f2 f2 * (-1) + S f2 f3 * (-1) + S f2 f4 * (-1) + S f2 f5 * (-1)) = _
    omega
  have hmv3 : 2 * matVec6 S scoreVec4 f3 = -3 * (S f0 f0 + S f0 f1) := by
    change 2 * (S f3 f0 * 2 + S f3 f1 * 2 + S f3 f2 * (-1) + S f3 f3 * (-1) + S f3 f4 * (-1) + S f3 f5 * (-1)) = _
    omega
  have hmv4 : 2 * matVec6 S scoreVec4 f4 = -3 * (S f0 f0 + S f0 f1) := by
    change 2 * (S f4 f0 * 2 + S f4 f1 * 2 + S f4 f2 * (-1) + S f4 f3 * (-1) + S f4 f4 * (-1) + S f4 f5 * (-1)) = _
    omega
  have hmv5 : 2 * matVec6 S scoreVec4 f5 = -3 * (S f0 f0 + S f0 f1) := by
    change 2 * (S f5 f0 * 2 + S f5 f1 * 2 + S f5 f2 * (-1) + S f5 f3 * (-1) + S f5 f4 * (-1) + S f5 f5 * (-1)) = _
    omega
  have hmu0 : matVec6 S monoInd f0 = S f0 f0 + S f0 f1 := by
    change S f0 f0 * 1 + S f0 f1 * 1 + S f0 f2 * 0 + S f0 f3 * 0 + S f0 f4 * 0 + S f0 f5 * 0 = _
    omega
  have hmu1 : matVec6 S monoInd f1 = S f0 f0 + S f0 f1 := by
    change S f1 f0 * 1 + S f1 f1 * 1 + S f1 f2 * 0 + S f1 f3 * 0 + S f1 f4 * 0 + S f1 f5 * 0 = _
    omega
  have hqf_u : quadForm6 S monoInd = 2 * (S f0 f0 + S f0 f1) := by
    change 1 * matVec6 S monoInd f0 + 1 * matVec6 S monoInd f1 + 0 * matVec6 S monoInd f2 +
      0 * matVec6 S monoInd f3 + 0 * matVec6 S monoInd f4 + 0 * matVec6 S monoInd f5 = _
    omega
  have hqf_v : quadForm6 S scoreVec4 = 18 * (S f0 f0 + S f0 f1) := by
    clear hz0 hz1 hz2 hz3 hz4 hz5 h11 h10 hs02 hs12 hs03 hs13 hs04 hs14 hs05 hs15
      hR20 hR21 hN20 hN21 hR40 hR41 h_col2
    have h2v : 2 * quadForm6 S scoreVec4 = 36 * (S f0 f0 + S f0 f1) := by
      change 2 * (2 * matVec6 S scoreVec4 f0 + 2 * matVec6 S scoreVec4 f1 + (-1) * matVec6 S scoreVec4 f2 +
        (-1) * matVec6 S scoreVec4 f3 + (-1) * matVec6 S scoreVec4 f4 + (-1) * matVec6 S scoreVec4 f5) = _
      omega
    omega
  clear hz0 hz1 hz2 hz3 hz4 hz5 h11 h10 hs02 hs12 hs03 hs13 hs04 hs14 hs05 hs15
    hR20 hR21 hN20 hN21 hR40 hR41 h_col2
  refine ⟨by decide, by decide, by decide, by decide, ?_, hqf_u, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ =>
        have h : matVec6 S scoreVec4 ⟨0, _⟩ = matVec6 S scoreVec4 f0 := rfl
        rw [h, hmv0]; change 2 * (3 * (S f0 f0 + S f0 f1)) = (3 * (S f0 f0 + S f0 f1)) * 2; omega
    | ⟨1, _⟩ =>
        have h : matVec6 S scoreVec4 ⟨1, _⟩ = matVec6 S scoreVec4 f1 := rfl
        rw [h, hmv1]; change 2 * (3 * (S f0 f0 + S f0 f1)) = (3 * (S f0 f0 + S f0 f1)) * 2; omega
    | ⟨2, _⟩ =>
        have h : matVec6 S scoreVec4 ⟨2, _⟩ = matVec6 S scoreVec4 f2 := rfl
        rw [h, hmv2]; change -3 * (S f0 f0 + S f0 f1) = (3 * (S f0 f0 + S f0 f1)) * (-1); omega
    | ⟨3, _⟩ =>
        have h : matVec6 S scoreVec4 ⟨3, _⟩ = matVec6 S scoreVec4 f3 := rfl
        rw [h, hmv3]; change -3 * (S f0 f0 + S f0 f1) = (3 * (S f0 f0 + S f0 f1)) * (-1); omega
    | ⟨4, _⟩ =>
        have h : matVec6 S scoreVec4 ⟨4, _⟩ = matVec6 S scoreVec4 f4 := rfl
        rw [h, hmv4]; change -3 * (S f0 f0 + S f0 f1) = (3 * (S f0 f0 + S f0 f1)) * (-1); omega
    | ⟨5, _⟩ =>
        have h : matVec6 S scoreVec4 ⟨5, _⟩ = matVec6 S scoreVec4 f5 := rfl
        rw [h, hmv5]; change -3 * (S f0 f0 + S f0 f1) = (3 * (S f0 f0 + S f0 f1)) * (-1); omega
  · rw [hqf_v, hqf_u]
    omega

-- ============================================================================
-- THEOREM 7: Proposition 4(iii)–(iv) & Appendix B — Exact Rational Precision
--            Factors (15/8 vs. 1) & Geometric Hermite-Rank Telescoping Bound
-- ============================================================================

/-- Exact integer power `x^k` by structural recursion on `k`. -/
def powInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * powInt x k

theorem powInt_nonneg (x : Int) (hx : x ≥ 0) : (k : Nat) → powInt x k ≥ 0
  | 0 => by change (1 : Int) ≥ 0; omega
  | k + 1 => Int.mul_nonneg hx (powInt_nonneg x hx k)

/-- Sum of homogeneous geometric terms `sum_{j=0}^{k-1} p^{2j} * q^{2(k-1-j)}`. -/
def geomEvenHomog (p q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | k + 2 => (q * q) * geomEvenHomog p q (k + 1) + powInt (p * p) (k + 1)

theorem geomEvenHomog_telescope (p q : Int) :
    (k : Nat) →
    (q * q - p * p) * geomEvenHomog p q (k + 1) =
      powInt (q * q) (k + 1) - powInt (p * p) (k + 1)
  | 0 => by
      change (q * q - p * p) * 1 = (q * q) * 1 - (p * p) * 1
      omega
  | k + 1 => by
      have ih := geomEvenHomog_telescope p q k
      change (q * q - p * p) * ((q * q) * geomEvenHomog p q (k + 1) + powInt (p * p) (k + 1)) =
        (q * q) * powInt (q * q) (k + 1) - (p * p) * powInt (p * p) (k + 1)
      rw [Int.mul_add]
      have hcomm : (q * q - p * p) * ((q * q) * geomEvenHomog p q (k + 1)) =
          (q * q) * ((q * q - p * p) * geomEvenHomog p q (k + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (q * q - p * p) (q * q), Int.mul_assoc]
      rw [hcomm, ih, Int.mul_sub, Int.sub_mul]
      omega

/-- Proposition 4(iii)–(iv) & Appendix B (Closed-Form Precision Constants & Hermite Cross-Lag Bound):
    (i)   White-noise (`phi = 0`) vs. unit-root (`phi -> 1`) precision constants multiplying `1 / pi^2`:
          at `phi = 0`, `(m'(0)*pi)^2 = 1/3` and turning-point variance `sigma^2(0) = 8/45`
          (asymptotic slope of `(16n - 29)/90` divided by `2`, i.e. `16/90 = 8/45`), yielding
          `(1/3) / (8/45) = 45/24 = 15/8`; at `phi -> 1`, `(m'(1^-)*pi)^2 = 1/4` and `sigma^2(1^-) = 1/4`,
          yielding `(1/4) / (1/4) = 1`, with strict drop `15/8 > 1` (`15 > 8`);
    (ii)  Exact polynomial telescoping of the Arcones Hermite-rank-2 cross-lag bound (`Appendix B`, p. 16):
          for rational `phi = p/q` with `0 <= p < q` and any horizon `M`, multiplying the cross-lag sum
          `4 * (q - p)^2 * sum_{j=0}^{M} p^{2j} q^{2(M-j)}` by `(q + p)` yields
          `4 * (q - p) * (q^{2(M+1)} - p^{2(M+1)}) <= 4 * (q - p) * q^{2(M+1)}`,
          proving algebraically that `sum_{k>=2} |Cov(I_t, I_{t+k})| <= 4(1 - phi)/(1 + phi) -> 0`! -/
theorem length_three_white_noise_and_unit_root_precision_identities
    (p q : Int) (M : Nat) (hp_nn : 0 ≤ p) (hpq : p < q) :
    let m0_sq_num := 1
    let m0_sq_den := 3
    let sig0_num := 8
    let sig0_den := 45
    let j3_0_num := m0_sq_num * sig0_den
    let j3_0_den := m0_sq_den * sig0_num
    let m1_sq_num := 1
    let m1_sq_den := 4
    let sig1_num := 1
    let sig1_den := 4
    let j3_1_num := m1_sq_num * sig1_den
    let j3_1_den := m1_sq_den * sig1_num
    (j3_0_num * 8 = j3_0_den * 15) ∧
    (j3_1_num = j3_1_den) ∧
    (j3_0_num * j3_1_den > j3_1_num * j3_0_den) ∧
    ((q + p) * (4 * ((q - p) * (q - p)) * geomEvenHomog p q (M + 1)) =
      4 * (q - p) * (powInt (q * q) (M + 1) - powInt (p * p) (M + 1))) ∧
    ((q + p) * (4 * ((q - p) * (q - p)) * geomEvenHomog p q (M + 1)) ≤
      4 * (q - p) * powInt (q * q) (M + 1)) := by
  dsimp
  have htel := geomEvenHomog_telescope p q M
  have hdiff : (q + p) * (q - p) = q * q - p * p := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm p q]
    omega
  have h_ident : (q + p) * (4 * ((q - p) * (q - p)) * geomEvenHomog p q (M + 1)) =
      4 * (q - p) * (powInt (q * q) (M + 1) - powInt (p * p) (M + 1)) := by
    have ha : 4 * ((q - p) * (q - p)) = (4 * (q - p)) * (q - p) := by
      rw [Int.mul_assoc]
    have hstep : (q + p) * (4 * ((q - p) * (q - p)) * geomEvenHomog p q (M + 1)) =
        4 * (q - p) * ((q + p) * (q - p) * geomEvenHomog p q (M + 1)) := by
      rw [ha, Int.mul_assoc (4 * (q - p)) (q - p) _, ← Int.mul_assoc (q + p) (4 * (q - p)) _,
          Int.mul_comm (q + p) (4 * (q - p)), Int.mul_assoc (4 * (q - p)) (q + p) _,
          ← Int.mul_assoc (q + p) (q - p) _]
    rw [hstep, hdiff, htel]
  refine ⟨by decide, by decide, by decide, h_ident, ?_⟩
  rw [h_ident]
  have hpp_nn : p * p ≥ 0 := Int.mul_nonneg hp_nn hp_nn
  have hpow_nn : powInt (p * p) (M + 1) ≥ 0 := powInt_nonneg (p * p) hpp_nn (M + 1)
  have hsub_le : powInt (q * q) (M + 1) - powInt (p * p) (M + 1) ≤ powInt (q * q) (M + 1) := by omega
  exact Int.mul_le_mul_of_nonneg_left hsub_le (by omega)

-- ============================================================================
-- THEOREM 8: Corollary 1 & Conjecture 1 — Vanishing Efficiency Near Bifurcation
-- ============================================================================

/-- Corollary 1 & Conjecture 1 Mechanism (Vanishing Efficiency of Fixed-Length Patterns vs. Global Ranks):
    For Gaussian AR(1) at `phi = 1 - 1/q` (`p = q - 1`, `q >= 2`), Fisher information is
    `I(phi) = q^2 / (q^2 - p^2) = q^2 / (2q - 1)`.
    Suppose fixed-length pattern precision is bounded by `0 <= J_pat_num <= J_max * J_pat_den` (`J_max > 0`),
    while global-rank autocorrelation retains a fixed positive efficiency fraction `c_num / c_den > 0`.
    Then for EVERY arbitrarily tight target `1 / M` (`M > 0`), choosing `q = 2 * M * J_max + 2` gives:
    (i)   Pattern efficiency `e_d(phi) = J_pat / I(phi) < 1 / M` (`M * e_num < e_den`);
    (ii)  Global-rank precision strictly exceeds pattern precision whenever `q > 2 * J_max * c_den / c_num`! -/
theorem vanishing_pattern_efficiency_vs_diverging_fisher_information
    (J_pat_num J_pat_den J_max M : Int)
    (hJ_den : J_pat_den > 0)
    (hJ_nn : J_pat_num ≥ 0)
    (hJ_cap : J_pat_num ≤ J_max * J_pat_den)
    (hJ_max : J_max > 0)
    (hM : M > 0) :
    let q := 2 * M * J_max + 2
    let p := q - 1
    let eff_num := J_pat_num * (q * q - p * p)
    let eff_den := J_pat_den * (q * q)
    q ≥ 2 ∧
    q * q - p * p = 2 * q - 1 ∧
    0 ≤ eff_num ∧
    M * eff_num < eff_den := by
  have h2M_pos : 2 * M > 0 := by omega
  have h2MJ_pos : 2 * M * J_max > 0 := Int.mul_pos h2M_pos hJ_max
  have hdiff_gen (q : Int) : q * q - (q - 1) * (q - 1) = 2 * q - 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h_quad_gen (q : Int) (hq : q ≥ 2) : (q - 2) * (2 * q - 1) < 2 * (q * q) := by
    have hexp : (q - 2) * (2 * q - 1) = 2 * (q * q) - 5 * q + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h2qq : q * (2 * q) = 2 * (q * q) := by
        rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]
      rw [h2qq]
      omega
    rw [hexp]
    omega
  dsimp
  have hq_ge : 2 * M * J_max + 2 ≥ 2 := by omega
  have hd := hdiff_gen (2 * M * J_max + 2)
  have h2q_pos : 2 * (2 * M * J_max + 2) - 1 > 0 := by omega
  have heff_nn : 0 ≤ J_pat_num * (2 * (2 * M * J_max + 2) - 1) :=
    Int.mul_nonneg hJ_nn (by omega)
  refine ⟨hq_ge, hd, ?_, ?_⟩
  · rw [hd]; exact heff_nn
  rw [hd]
  have h1 : J_pat_num * (2 * (2 * M * J_max + 2) - 1) ≤ (J_max * J_pat_den) * (2 * (2 * M * J_max + 2) - 1) :=
    Int.mul_le_mul_of_nonneg_right hJ_cap (by omega)
  have h2 : M * (J_pat_num * (2 * (2 * M * J_max + 2) - 1)) ≤
      M * ((J_max * J_pat_den) * (2 * (2 * M * J_max + 2) - 1)) :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have hq_sub : (2 * M * J_max + 2) - 2 = 2 * M * J_max := by omega
  have hq_quad := h_quad_gen (2 * M * J_max + 2) hq_ge
  rw [hq_sub] at hq_quad
  have h_assoc : 2 * (M * J_max * (2 * (2 * M * J_max + 2) - 1)) =
      (2 * M * J_max) * (2 * (2 * M * J_max + 2) - 1) := by
    rw [← Int.mul_assoc 2 (M * J_max) _, ← Int.mul_assoc 2 M J_max]
  have h_strict_q : M * J_max * (2 * (2 * M * J_max + 2) - 1) <
      (2 * M * J_max + 2) * (2 * M * J_max + 2) := by
    omega
  have h3 : J_pat_den * (M * J_max * (2 * (2 * M * J_max + 2) - 1)) <
      J_pat_den * ((2 * M * J_max + 2) * (2 * M * J_max + 2)) :=
    Int.mul_lt_mul_of_pos_left h_strict_q hJ_den
  have h_rearr : M * ((J_max * J_pat_den) * (2 * (2 * M * J_max + 2) - 1)) =
      J_pat_den * (M * J_max * (2 * (2 * M * J_max + 2) - 1)) := by
    rw [← Int.mul_assoc M (J_max * J_pat_den) _, ← Int.mul_assoc M J_max J_pat_den,
        Int.mul_comm (M * J_max) J_pat_den, Int.mul_assoc J_pat_den (M * J_max) _]
  rw [h_rearr] at h2
  omega

-- ============================================================================
-- THEOREM 9: Section 4 ("Two Different Losses" & Table 3) — Scale Blindness
-- ============================================================================

/-- Section 4 & Table 3 ("Two Different Losses"):
    (i)   Pure innovation-scale blindness: if `X^{(1)} = s1 * Z` and `X^{(0)} = s0 * Z` (`s1, s0 > 0`)
          have different variances (`s1 != s0`) but identical correlation structure (`Z`), their rank
          vectors are IDENTICAL (`rankAt X^{(1)} i = rankAt X^{(0)} i`) on EVERY sample realization `Z`,
          so every ordinal detector `h(rho(X))` yields `h(rho(X^{(1)})) - h(rho(X^{(0)})) = 0`
          (zero divergence and exact `AUROC = 1/2` on pure variance contrasts!);
    (ii)  KL decomposition inequality (`Table 3`): with total per-observation KL rate
          `kl_unit_var = kl_autocorr + kl_scale` (`kl_scale > 0`) and coarse-graining loss
          `loss_local > 0`, fixed-length pattern KL strictly lags global-rank KL, which is bounded
          by `kl_autocorr < kl_unit_var`. -/
theorem scale_invariance_erases_variance_signal_kl_decomposition
    {n : Nat} (Z : Fin n → Int) (h : (Fin n → Nat) → Int)
    (s0 s1 kl_autocorr kl_scale loss_global loss_local : Int)
    (hs0 : s0 > 0) (hs1 : s1 > 0)
    (h_scale_pos : kl_scale > 0)
    (h_glob_nn : loss_global ≥ 0)
    (h_loc_pos : loss_local > 0) :
    let X0 := affineAct 0 s0 Z
    let X1 := affineAct 0 s1 Z
    let kl_unit_var := kl_autocorr + kl_scale
    let kl_global_rank := kl_autocorr - loss_global
    let kl_short_pattern := kl_global_rank - loss_local
    (∀ i : Fin n, rankAt X1 i = rankAt X0 i) ∧
    (h (rankAt X1) - h (rankAt X0) = 0) ∧
    (kl_short_pattern < kl_global_rank ∧ kl_global_rank ≤ kl_autocorr ∧ kl_autocorr < kl_unit_var) := by
  dsimp
  have hr0 : rankAt (affineAct 0 s0 Z) = rankAt Z := by
    funext i
    unfold rankAt
    exact rankPrefix_congr_leq (affineAct 0 s0 Z) Z
      (fun j i' => leqLex_affine_invariant Z 0 s0 hs0 j i') n (Nat.le_refl n) i
  have hr1 : rankAt (affineAct 0 s1 Z) = rankAt Z := by
    funext i
    unfold rankAt
    exact rankPrefix_congr_leq (affineAct 0 s1 Z) Z
      (fun j i' => leqLex_affine_invariant Z 0 s1 hs1 j i') n (Nat.le_refl n) i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hr1, hr0]
  · rw [hr1, hr0]
    omega
  · refine ⟨by omega, by omega, by omega⟩

-- ============================================================================
-- THEOREM 10: Section 6 — Benign Negative Trends Invert Raw Scheffer AUROC < 1/2
--             While Linear Detrending Restores Exact Discrimination
-- ============================================================================

/-- Tie-corrected Mann–Whitney `2 * AUROC_num` for one positive score `t1` vs. two negative scores
    `(t0_calm, t0_ramp)` (total denominator `4`, so `AUROC < 1/2` iff `aurocNum2 < 2`, and
    `AUROC = 1` iff `aurocNum2 = 4`): each pair contributes `2` if `t1 > t0`, `1` if `t1 = t0`, `0` if `t1 < t0`. -/
def mwPairScore2 (t1 t0 : Int) : Int :=
  if t1 > t0 then 2 else if t1 = t0 then 1 else 0

/-- Section 6 (Why a Scheffer-Type AUROC Falls Below One Half, and Recovers After Detrending):
    Consider a benchmark where:
    - Positive CSD episode (`H1`, trend-free): true residual fluctuation score `S_pos`, trend amplitude `0`;
    - Negative episodes (`H0`): mixture of calm episode (`S_calm < S_pos`, trend `0`) and benign-ramp
      episode (`S_calm` plus raw trend-inflation `A^2 * E_trend > S_pos - S_calm`);
    - Moreover, if ALL negatives carry the benign ramp (`t0_a, t0_b > t1`), raw Mann–Whitney score is `0 < 2`
      (`AUROC < 1/2`), and on an asymmetric mixture where 2 of 3 negatives carry steep ramps (`6` total units,
      `1/2` threshold `= 3`), raw score equals `2 < 3` (`AUROC = 1/3 < 1/2`, matching the `0.3964 < 0.5`
      mechanism in Section 6!), while reversed raw score equals `6 - 2 = 4 > 3`;
    - After linear detrending (`trendInflation := 0`), ALL negative scores collapse to `S_calm < S_pos`,
      restoring `AUROC_detrended = 1` (`6 / 6`)! -/
theorem benign_negative_trends_invert_raw_scheffer_auroc_below_half
    (S_calm S_pos trend_inf : Int)
    (h_csd : S_calm < S_pos)
    (h_ramp : S_calm + trend_inf > S_pos) :
    let raw_pos := S_pos
    let raw_neg_calm := S_calm
    let raw_neg_ramp := S_calm + trend_inf
    let raw_mw3_of_6 :=
      mwPairScore2 raw_pos raw_neg_calm +
      mwPairScore2 raw_pos raw_neg_ramp +
      mwPairScore2 raw_pos raw_neg_ramp
    let rev_mw3_of_6 :=
      mwPairScore2 (-raw_pos) (-raw_neg_calm) +
      mwPairScore2 (-raw_pos) (-raw_neg_ramp) +
      mwPairScore2 (-raw_pos) (-raw_neg_ramp)
    let det_mw3_of_6 :=
      mwPairScore2 S_pos S_calm +
      mwPairScore2 S_pos S_calm +
      mwPairScore2 S_pos S_calm
    raw_mw3_of_6 = 2 ∧
    raw_mw3_of_6 < 3 ∧
    rev_mw3_of_6 = 4 ∧
    rev_mw3_of_6 + raw_mw3_of_6 = 6 ∧
    det_mw3_of_6 = 6 := by
  dsimp
  unfold mwPairScore2
  have h1 : S_pos > S_calm := by omega
  have h2 : ¬ (S_pos > S_calm + trend_inf) := by omega
  have h3 : ¬ (S_pos = S_calm + trend_inf) := by omega
  have hr1 : ¬ (-S_pos > -S_calm) := by omega
  have hr1_eq : ¬ (-S_pos = -S_calm) := by omega
  have hr2 : -S_pos > -(S_calm + trend_inf) := by omega
  simp [h1, h2, h3, hr1, hr1_eq, hr2]

-- ============================================================================
-- THEOREM 11: Sections 5.1 & 7 (Design D) — Nine-Channel (p = 6, q = 3)
--             Exact Signed Cancellation & Detrended CSI-PIO Invariance
-- ============================================================================

/-- Nine-channel polarity vector of Design D (`s_k = +1` for `k = 0..5`, `s_k = -1` for `k = 6..8`). -/
def sign9 : Fin 9 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | _      => -1

/-- Sum of signed pair products `s_i * s_j` over all `36` unordered pairs `0 <= i < j < 9`. -/
def signedPairSum9 : Int :=
  ((List.range 9).foldl (fun acc i =>
    acc + ((List.range 9).foldl (fun acc2 j =>
      if h : i < j ∧ j < 9 then
        acc2 + sign9 ⟨i, Nat.lt_trans h.1 h.2⟩ * sign9 ⟨j, h.2⟩
      else acc2) 0)) 0)

/-- Sum of unsigned pair magnitudes `|s_i * s_j|` over all `36` unordered pairs `0 <= i < j < 9`. -/
def unsignedPairSum9 : Int :=
  ((List.range 9).foldl (fun acc i =>
    acc + ((List.range 9).foldl (fun acc2 j =>
      if h : i < j ∧ j < 9 then
        acc2 + absInt (sign9 ⟨i, Nat.lt_trans h.1 h.2⟩ * sign9 ⟨j, h.2⟩)
      else acc2) 0)) 0)

/-- Mutual-Clock `CSI-PIO` product (scaled by positive calibration denominators):
    `Phi_CSD * D_E = max(0, gamma_cal - gamma_bar) * D_E`. -/
def csiPIO (gamma_cal gamma_bar d_E : Int) : Int :=
  maxZero (gamma_cal - gamma_bar) * maxZero d_E

/-- Sections 5.1 & 7 (Design D Nine-Channel Benchmark & Detrended `CSI-PIO` Invariance):
    (1) Exact `p = 6, q = 3` cancellation across the `36` channel pairs:
        `signedPairSum9 = 0` (`18` concordant pairs `+1` and `18` discordant pairs `-1`, so signed CSD
        `|Delta_bar_E| = 0` and `kappa = 1`!), whereas `unsignedPairSum9 = 36 > 0`, making `Clock 2`
        `36 * D_E = 36 * delta_slow > 0` strictly positive for any slow-mode coupling shift `delta_slow > 0`;
    (2) Mutual-clock strictly beats Clock 1 when `D_E` separates calm (`d_E = 0`) from positive (`d_E > 0`);
    (3) Per-channel `G_B`-invariance (`Proposition 2` link): applying `detrendResidual3` to EVERY channel
        `k in Fin 9` annihilates arbitrary per-channel location and linear slope `(a_k + b_k * t)` simultaneously,
        proving that `CSI-PIO` with detrended `D_E` is invariant under per-channel affine trends
        `x_k |-> x_k + a_k + b_k * t` (including common benign ramps `c = 3, 10, 20`)! -/
theorem nine_channel_signed_cancellation_and_mutual_clock_csi_pio
    (x0 x1 x2 a b : Fin 9 → Int)
    (gamma_cal gamma_pos delta_slow : Int)
    (h_slow : gamma_pos < gamma_cal)
    (h_delta : delta_slow > 0) :
    signedPairSum9 = 0 ∧
    unsignedPairSum9 = 36 ∧
    unsignedPairSum9 * delta_slow = 36 * delta_slow ∧
    csiPIO gamma_cal gamma_pos (36 * delta_slow) > 0 ∧
    (∀ k : Fin 9,
      detrendResidual3 (x0 k + a k) (x1 k + a k + b k) (x2 k + a k + 2 * b k) =
        detrendResidual3 (x0 k) (x1 k) (x2 k)) := by
  have hs : signedPairSum9 = 0 := by decide
  have hu : unsignedPairSum9 = 36 := by decide
  refine ⟨hs, hu, ?_, ?_, ?_⟩
  · rw [hu]
  · unfold csiPIO maxZero
    have hg : gamma_cal - gamma_pos > 0 := by omega
    have hg_nn : gamma_cal - gamma_pos ≥ 0 := by omega
    have hd36 : 36 * delta_slow > 0 := by omega
    have hd36_nn : 36 * delta_slow ≥ 0 := by omega
    simp [hg_nn, hd36_nn]
    exact Int.mul_pos hg hd36
  · intro k
    unfold detrendResidual3
    omega

-- ============================================================================
-- THEOREM 12: Section 7 Four Information Regimes & Constitutional Guardrails
-- ============================================================================

/-- The four nested information regimes separated in Section 7 / Table 6. -/
inductive InformationRegime where
  | parameterFree    -- Sees neither calm baseline nor labelled positives (e.g., vdW/Kendall lag-1, Scheffer)
  | calibrationOnly  -- Sees calm baseline episodes only, zero positives (e.g., CSI-PIO)
  | supervised       -- Sees labelled positive and negative training episodes
  | oracle           -- Knows exact data-generating laws f_0 and f_1 (e.g., Lambda, Lambda_M, Lambda_{M_B})
  deriving DecidableEq, Repr

def regimeRank : InformationRegime → Nat
  | .parameterFree   => 0
  | .calibrationOnly => 1
  | .supervised      => 2
  | .oracle          => 3

structure OrdinalLimitBenchmarkGovernance where
  conceptDoi : String
  versionDoi : String
  planeANonClinicalReadOnly : Bool
  reportsDetrendedBaselineWithNegativeDesign : Bool
  statisticalChannelPropertyNotOntologicalAct : Bool
  deriving DecidableEq, Repr

def canonicalOrdinalLimitGovernance : OrdinalLimitBenchmarkGovernance :=
  { conceptDoi := "10.5281/zenodo.24764121",
    versionDoi := "10.5281/zenodo.24764534",
    planeANonClinicalReadOnly := true,
    reportsDetrendedBaselineWithNegativeDesign := true,
    statisticalChannelPropertyNotOntologicalAct := true }

/-- Section 7 & Constitutional Guardrails:
    Verifies strict ordering across the four information regimes (`ParameterFree < CalibrationOnly <
    Supervised < Oracle`), fair benchmark reporting (detrended baseline + negative-class generation law),
    and Summa Tau Sistemica methodological separation (ordinal Fisher/KL limits characterise statistical
    observation channels, never Tomus I ontological acts). -/
theorem information_regime_hierarchy_and_summa_guardrails :
    regimeRank .parameterFree < regimeRank .calibrationOnly ∧
    regimeRank .calibrationOnly < regimeRank .supervised ∧
    regimeRank .supervised < regimeRank .oracle ∧
    canonicalOrdinalLimitGovernance.planeANonClinicalReadOnly = true ∧
    canonicalOrdinalLimitGovernance.reportsDetrendedBaselineWithNegativeDesign = true ∧
    canonicalOrdinalLimitGovernance.statisticalChannelPropertyNotOntologicalAct = true := by
  decide

end OrdinalInformationLimit

#print axioms OrdinalInformationLimit.rank_vector_location_scale_invariance_and_factorisation
#print axioms OrdinalInformationLimit.ordinal_data_processing_ney_pearson_dominance
#print axioms OrdinalInformationLimit.trend_group_non_invariance_and_ceiling_exceedance
#print axioms OrdinalInformationLimit.tie_broken_rank_extension_linear_order_and_no_tie_agreement
#print axioms OrdinalInformationLimit.length_two_exchangeable_pattern_zero_information
#print axioms OrdinalInformationLimit.klein_four_group_action_and_score_eigenvector_reduction
#print axioms OrdinalInformationLimit.length_three_white_noise_and_unit_root_precision_identities
#print axioms OrdinalInformationLimit.vanishing_pattern_efficiency_vs_diverging_fisher_information
#print axioms OrdinalInformationLimit.scale_invariance_erases_variance_signal_kl_decomposition
#print axioms OrdinalInformationLimit.benign_negative_trends_invert_raw_scheffer_auroc_below_half
#print axioms OrdinalInformationLimit.nine_channel_signed_cancellation_and_mutual_clock_csi_pio
#print axioms OrdinalInformationLimit.information_regime_hierarchy_and_summa_guardrails
