import ContinualLearning.Colours

/-! Colour collisions and the logarithmic frequency bound for any finite alphabet. -/
namespace ContinualLearning.Info
open Real Finset
open scoped Classical
noncomputable section

lemma uniform_log {C : Type} [Fintype C] [Nonempty C] (x : C → ℝ) (m : ℝ)
    (hx : ∀ c, 0 < x c) (hm : 0 < m) (mean : ∑ c, x c = (Fintype.card C:ℝ) * m) :
    (∑ c, (1/(Fintype.card C:ℝ)) * log (x c)) ≤ log m := by
  have pos : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have tangent (c : C) : log (x c) ≤ log m + (x c / m - 1) := by
    have t := log_le_sub_one_of_pos (div_pos (hx c) hm)
    rw [log_div (hx c).ne' hm.ne'] at t
    linarith
  rw [← mul_sum, one_div, inv_mul_le_iff₀ pos]
  refine (sum_le_sum (s := univ) (fun c _ => tangent c)).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, mean,
    mul_inv_cancel_right₀ hm.ne']
  simp

variable {A : Type} [Fintype A] [Group A] {n : ℕ}

/-- For every pair, equal component labels force a match. Unequal ones give
a match in exactly one out of `card A` assignments. -/
lemma row_mean (idx : Fin n → Fin n) (i : Fin n) :
    (Fintype.card A : ℝ) * (∑ c : Fin n → A, freq (c ∘ idx) i) =
    (n + ((Fintype.card A : ℝ) - 1) * size (fun x y => idx x = idx y) i) *
      Fintype.card (Fin n → A) := by
  have per (j : Fin n) : (Fintype.card A : ℝ) *
      (∑ c : Fin n → A, if c (idx j) = c (idx i) then 1 else 0 : ℝ) =
      (1 + ((Fintype.card A : ℝ)-1) * (if idx i = idx j then 1 else 0)) *
        Fintype.card (Fin n → A) := by
    by_cases e : idx i = idx j
    · simp [e]
    · simpa [e] using sameColour (A := A) _ _ (Ne.symm e)
  have occ (c : Fin n → A) : freq (c ∘ idx) i =
      (∑ j, if c (idx j) = c (idx i) then 1 else 0 : ℝ) := by
    rw [freq, Fintype.card_subtype, ← sum_boole]
    rfl
  simp_rw [occ]
  rw [sum_comm, mul_sum]
  simp_rw [per]
  rw [← sum_mul, sum_add_distrib, ← mul_sum, size, Fintype.card_subtype, ← sum_boole]
  simp

theorem row_jensen (hn : 0 < n) (idx : Fin n → Fin n) (i : Fin n) :
    (∑ c : Fin n → A, (1/(Fintype.card (Fin n → A):ℝ)) *
      Real.log ((Fintype.card A : ℝ) * freq (c ∘ idx) i / n)) ≤
      Real.log (1 + ((Fintype.card A : ℝ) - 1) * size (fun x y => idx x = idx y) i / n) := by
  have ar : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  apply uniform_log
  · intro c
    exact div_pos (mul_pos (zero_lt_one.trans_le ar) (freq_pos _ _)) nr
  · have nonneg := sub_nonneg.mpr ar
    positivity
  · simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    rw [row_mean]
    field_simp

end
end ContinualLearning.Info
