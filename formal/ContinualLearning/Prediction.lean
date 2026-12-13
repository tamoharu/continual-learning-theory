import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite Pinsker and weighted averaging in natural-log units. -/
namespace ContinualLearning.Prediction
open Real

-- Rational lower envelope. Its second derivative is 27/(x+2)^3.
noncomputable def gap (x : ℝ) := x * log x + 1 - x - 3 / 2 * (x - 4 + 9 / (x + 2))
noncomputable def slope (x : ℝ) := log x - 3 / 2 + 27 / (2 * (x + 2)^2)

theorem gapDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have h := hasDerivAt_id' x
  have d := (((h.mul (Real.hasDerivAt_log hx.ne')).add_const 1).sub h).sub
    (((h.sub_const 4).add ((hasDerivAt_const x (9:ℝ)).div
      (h.add_const 2) (show x + 2 ≠ 0 by linarith))).const_mul (3/2))
  convert d using 1
  unfold slope
  field_simp
  ring

theorem slopeDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope ((x - 1)^2 * (x + 8) / (x * (x + 2)^3)) x := by
  have h := hasDerivAt_id' x
  have d := ((Real.hasDerivAt_log hx.ne').sub_const (3/2)).add
    ((hasDerivAt_const x (27:ℝ)).div (((h.add_const 2).pow 2).const_mul 2)
      (show 2 * (x + 2)^2 ≠ 0 by positivity))
  convert d using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem gapNonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap x := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num [gap]
  have mon : MonotoneOn slope (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
      (fun t ht => (slopeDeriv ht).continuousAt.continuousWithinAt)
      (fun t ht => (slopeDeriv (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have : 0 < t := interior_subset ht
    positivity
  have z : slope 1 = 0 := by norm_num [slope]
  have a : gap 1 = 0 := by norm_num [gap]
  have one : (1:ℝ) ∈ Set.Ioi 0 := by simp
  rw [← a]
  rcases le_total x 1 with h | h
  · have sub : Set.Icc x 1 ⊆ Set.Ioi (0:ℝ) := fun _ ht => hx.trans_le ht.1
    have anti : AntitoneOn gap (Set.Icc x 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1)
        (fun _ ht => (gapDeriv (sub ht)).continuousAt.continuousWithinAt)
        (fun _ ht => (gapDeriv (sub (interior_subset ht))).hasDerivWithinAt)
        (fun _ ht => (mon (sub (interior_subset ht)) one (interior_subset ht).2).trans z.le)
    exact anti (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  · have sub : Set.Icc 1 x ⊆ Set.Ioi (0:ℝ) := fun _ ht => zero_lt_one.trans_le ht.1
    have inc : MonotoneOn gap (Set.Icc 1 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
        (fun _ ht => (gapDeriv (sub ht)).continuousAt.continuousWithinAt)
        (fun _ ht => (gapDeriv (sub (interior_subset ht))).hasDerivWithinAt)
        (fun _ ht => z.ge.trans (mon one (sub (interior_subset ht)) (interior_subset ht).1))
    exact inc (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h


noncomputable def divTerm (p q : ℝ) := p * (log p - log q) + q - p

theorem pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ac : 0 < p → 0 < q) :
    0 ≤ divTerm p q ∧ (p - q)^2 ≤ ((p + 2*q)/3) * (2 * divTerm p q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [divTerm, zero_mul, zero_add, sub_zero]
    exact ⟨hq, by nlinarith [sq_nonneg q]⟩
  have qp := ac hp
  have n := mul_nonneg (gapNonneg (div_nonneg hp.le hq)) qp.le
  unfold gap at n
  rw [Real.log_div hp.ne' qp.ne'] at n
  have r : 0 ≤ divTerm p q - 3*(p-q)^2/(2*(p+2*q)) := by
    convert n using 1
    unfold divTerm
    field_simp
    ring
  have h : 0 < 2*(p+2*q) := by positivity
  have l := (div_le_iff₀ h).mp (sub_nonneg.mp r)
  constructor
  · exact le_trans (by positivity) (sub_nonneg.mp r)
  · linarith

open scoped Classical
variable {A : Type} [Fintype A]

theorem pinsker (p q : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ac : ∀ i, 0 < p i → 0 < q i) (P : ∑ i, p i = 1) (Q : ∑ i, q i = 1)
    (E : A → Prop) :
    2 * ((∑ i, if E i then p i else 0) - (∑ i, if E i then q i else 0))^2 ≤
      ∑ i, p i * (log (p i) - log (q i)) := by
  let r := fun i => if E i then p i - q i else q i - p i
  have aux (i : A) := pointwise (hp i) (hq i) (ac i)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := r) (f := fun i => (p i + 2*q i)/3) (g := fun i => 2*divTerm (p i) (q i))
    (fun i _ => by have := hp i; have := hq i; positivity)
    (fun i _ => mul_nonneg (by norm_num) (aux i).1)
    (fun i _ => by unfold r; split; exact (aux i).2; rw [sub_sq_comm]; exact (aux i).2)
  have eq (i : A) : r i =
      2*((if E i then p i else 0)-(if E i then q i else 0)) + q i - p i := by
    unfold r; split <;> ring
  simp_rw [eq, divTerm] at cs
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    div_eq_mul_inv, ← Finset.sum_mul, P, Q] at cs
  linarith
end ContinualLearning.Prediction
