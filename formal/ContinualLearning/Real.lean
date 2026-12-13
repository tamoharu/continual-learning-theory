import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ContinualLearning
variable {I : Type} [Fintype I]

-- Channelwise scaling preserves every output coordinate, for any fixed gate.
theorem ffnInvariant (u gate d s : I → ℝ) (nz : ∀ i, s i ≠ 0) :
    (∑ i, (u i * s i) * gate i * (d i / s i)) = ∑ i, u i * gate i * d i := by
  apply Finset.sum_congr rfl
  intro i _
  have := nz i
  field_simp

-- Two deterministic actions under equal priors. p and q are conditional masses.
noncomputable def risk (p q : I → ℝ) (rule : I → Bool) : ℝ :=
  (∑ i, if rule i then p i else q i) / 2

noncomputable def tv (p q : I → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

theorem bestRisk (p q : I → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    (∀ rule, (1 - tv p q)/2 ≤ risk p q rule) ∧
    ∃ rule, risk p q rule = (1 - tv p q)/2 := by
  have eq : (∑ i, min (p i) (q i)) / 2 = (1 - tv p q)/2 := by
    have h (i : I) : min (p i) (q i) = (p i + q i - |p i - q i|)/2 := by
      rcases le_total (p i) (q i) with a | a
      · rw [min_eq_left a, abs_of_nonpos (sub_nonpos.mpr a)]; linarith
      · rw [min_eq_right a, abs_of_nonneg (sub_nonneg.mpr a)]; linarith
    simp_rw [h]
    unfold tv
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hp, hq]
    linarith
  rw [← eq]
  constructor
  · intro rule
    unfold risk
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  · refine ⟨fun i => decide (p i ≤ q i), ?_⟩
    simp [risk, min_def]

theorem tvNecessary (p q : I → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (rule : I → Bool) (low : risk p q rule ≤ 1/10) : 4/5 ≤ tv p q := by
  linarith [(bestRisk p q hp hq).1 rule]

-- One row's norm estimate, assuming the triangle inequality bound for that update.
theorem convexBound (old fresh after rate bound : ℝ)
    (lo : 0 ≤ rate) (hi : rate ≤ 1) (a : old ≤ bound) (b : fresh ≤ bound)
    (triangle : after ≤ (1-rate)*old + rate*fresh) : after ≤ bound := by
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi), mul_le_mul_of_nonneg_left b lo]

theorem fourthPowerSeparation :
    (1:ℝ) + 0 = 1/2 + 1/2 ∧ (1:ℝ)^4 + 0^4 = 8*((1/2)^4 + (1/2)^4) := by
  norm_num

theorem boundedStream {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w x : ℕ → E) (a b : ℕ → ℝ) (init : w 0 = 0)
    (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 1) (hb : ∀ n, b n ∈ Set.Icc (0:ℝ) 2)
    (hx : ∀ n, ‖x n‖ ≤ 1)
    (step : ∀ n, w (n+1) = (1-a n) • w n + a n • (b n • x n)) (n : ℕ) :
    ‖w n‖ ≤ 2 := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [step n]
    have h := norm_add_le ((1-a n) • w n) (a n • (b n • x n))
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ha n).2),
        abs_of_nonneg (ha n).1, abs_of_nonneg (hb n).1] at h
    exact convexBound _ _ _ _ _ (ha n).1 (ha n).2 ih
      ((mul_le_of_le_one_right (hb n).1 (hx n)).trans (hb n).2) h

theorem mixtureBound (p r a : ℝ) (hp : 0 ≤ p) (ha : 0 < a) (h : a ≤ 1) :
    r ≤ ((1-a)*p + a*r)/a := by
  rw [le_div_iff₀ ha]
  linarith [mul_nonneg (sub_nonneg.mpr h) hp]

theorem invisibleDirection {V : Type} (p r : V → ℝ) (v : V)
    (hp : p v = 0) (hr : 0 < r v) :
    ¬ ∃ c : ℝ, ∀ x, r x ≤ c * p x := by
  rintro ⟨c, bound⟩
  exact (not_le.mpr hr) (by simpa [hp] using bound v)

end ContinualLearning
