import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ContinualLearning.ER
open Real

/-- Compare secants of the exponential without assuming a branching-process theorem. -/
theorem secant {x r b : ℝ} (hb : 0 < b) (hx : 0 < x) (xr : x < r) :
    x * (1-exp (-b*r)) < r * (1-exp (-b*x)) := by
  have h (t u : ℝ) (ne : t ≠ u) : exp t * (1 + (u-t)) < exp u := by
    rw [add_comm 1]
    have e := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr (Ne.symm ne))) (exp_pos t)
    rwa [← exp_add, add_sub_cancel] at e
  have a := h (-b*x) 0 (by exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hx).ne)
  rw [exp_zero] at a
  have c := h (-b*x) (-b*r) (ne_of_gt (mul_lt_mul_of_neg_left xr (neg_lt_zero.mpr hb)))
  linarith only [mul_lt_mul_of_pos_left a (sub_pos.mpr xr), mul_lt_mul_of_pos_left c hx]

theorem tangentLog {r d : ℝ} (hd : 0 ≤ d)
    (e : 1/(1+d) = 1-r) (t : ℝ) :
    log (1+d) + r*t ≤ log (1+d*exp t) := by
  have dro : (1+d)*r = d := by
    rw [div_eq_iff (by positivity : (1:ℝ)+d ≠ 0)] at e
    linarith
  apply exp_le_exp.mp
  rw [exp_add, exp_log (by positivity), exp_log (by positivity)]
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-(r*t))) (exp_pos (r*t)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at a
  have c := mul_le_mul_of_nonneg_left (add_one_le_exp (t-r*t)) (exp_pos (r*t)).le
  rw [← exp_add, add_sub_cancel] at c
  linarith only [a, mul_le_mul_of_nonneg_left c hd,
    congrArg (fun x => exp (r*t) * t * x) dro]

theorem logTiltLower {d : ℝ} (hd : 0 < d) (t : ℝ) :
    d / (d + exp (-t)) ≤ log (1+d*exp t) := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr
    (show 0 < 1+d*exp t from by positivity))
  rw [log_inv] at e
  suffices h : d / (d + exp (-t)) = 1 - (1+d*exp t)⁻¹ by linarith
  rw [exp_neg]
  have := exp_pos t
  field_simp
  ring

theorem tilts {b ρ r : ℝ} (hb : 0 < b) (hr : 0 < r) (hlt : r < ρ)
    (hρ : ρ < 1) (fixed : ρ = 1 - exp (-b*ρ)) :
    ∃ δ d₁ d₂ c : ℝ, 0 < δ ∧ 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 < c ∧ 1/(1+d₁) = 1-r ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ δ → log (1+d₁) ≤ (1-x)*log (1+d₁*exp (b*x))) ∧
    (∀ x : ℝ, δ ≤ x → x ≤ r → log (1+d₂) + c ≤ (1-x)*log (1+d₂*exp (b*x))) := by
  have r1 := hlt.trans hρ
  have rpos := sub_pos.mpr r1
  have gap : exp (-b*r) < 1-r := by
    have s := secant hb hr hlt
    rw [← fixed] at s
    apply lt_of_mul_lt_mul_left _ (hr.trans hlt).le
    linarith
  let d := r/(1-r)
  have hd : 0 < d := by unfold d; positivity
  have q : 1/(1+d) = 1-r := by unfold d; field_simp; ring
  have l : log (1+d) < b*r := by
    rw [neg_mul, exp_neg] at gap
    rw [← q, one_div] at gap
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr
      ((inv_lt_inv₀ (exp_pos _) (by positivity)).mp gap)
  let δ := (b*r - log (1+d))/(b*r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr l) (by positivity)
  let a := δ * (1-r-exp (-b*r))/(2*r)
  have ha : 0 < a := div_pos (mul_pos hδ (sub_pos.mpr gap)) (by positivity)
  refine ⟨δ,d,a,a*a/(1+a),hδ,hd.le,ha.le,by positivity,q,?_,?_⟩
  · intro x hx xu
    have le := (le_div_iff₀ (mul_pos hb hr)).mp xu
    have lo : 0 ≤ 1-x := by
      have h0 := log_nonneg (show 1 ≤ 1+d by linarith)
      apply nonneg_of_mul_nonneg_left _ (mul_pos hb hr)
      linarith
    have := mul_le_mul_of_nonneg_left (tangentLog hd.le q (b*x)) lo
    linarith [mul_le_mul_of_nonneg_right le hx]
  · intro x xδ xr
    have hx := hδ.trans_le xδ
    have h := show x * (1-exp (-b*r)) ≤ r * (1-exp (-b*x)) by
      rcases xr.eq_or_lt with h|h
      · rw [h]
      · exact (secant hb hx h).le
    have hh : exp (-(b*x)) + 2*a ≤ 1-x := by
      rw [← neg_mul]
      apply le_of_mul_le_mul_left _ hr
      have qa : a*(2*r) = δ*(1-r-exp (-b*r)) := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right xδ (sub_pos.mpr gap).le]
    have lo := logTiltLower ha (b*x)
    have eq := log_le_sub_one_of_pos (show 0 < 1+a by positivity)
    have pos := exp_pos (-(b*x))
    have t : a/(1+a) ≤ a/(a+exp (-(b*x))) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    have step := mul_le_mul_of_nonneg_left lo (show 0 ≤ 1-x by linarith)
    have h1 := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ a/(a+exp (-(b*x))) by positivity)
    have h2 := mul_le_mul_of_nonneg_left t ha.le
    have h3 := mul_div_cancel₀ a (show a+exp (-(b*x)) ≠ 0 by positivity)
    simp only [div_eq_mul_inv] at h1 h2 step h3 ⊢
    linarith
end ContinualLearning.ER
