import ContinualLearning.Exchange

/-! Finite exchangeability with the factorial stabilizer bound. -/
namespace ContinualLearning.Info
noncomputable section
open scoped Classical
variable {Ω A : Type} {n : ℕ}

def hist (w : Fin n → A) (a : A) : ℕ :=
  Fintype.card {i // w i = a}

theorem hist_sum [Fintype A] (w : Fin n → A) : ∑ a, hist w a = n := by
  simpa only [hist, Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv w)

theorem hist_prod [Fintype A] (w : Fin n → A) :
    (∏ a, (hist w a : ℝ) ^ hist w a) = ∏ i, freq w i := by
  rw [← (Equiv.sigmaFiberEquiv w).prod_comp, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro a _
  have same (i : {i // w i = a}) : freq w i.val = hist w a := by
    unfold freq hist
    rw [i.property]
  simp only [Equiv.sigmaFiberEquiv_apply, same, Finset.prod_const, Finset.card_univ]
  rfl

/-- Fix one permutation sending w to z. Dividing any other such permutation by
it gives a permutation of each fiber of w, which determines the original map. -/
theorem orbitFactorials [Fintype A] (w z : Fin n → A) :
    (∑ e : Equiv.Perm (Fin n), if w ∘ e = z then 1 else 0 : ℝ) ≤
      ∏ a : A, ((hist w a).factorial : ℝ) := by
  let T := {e : Equiv.Perm (Fin n) // w ∘ e = z}
  by_cases ht : Nonempty T
  · obtain ⟨r⟩ := ht
    let shift := fun e : T => r.val.symm.trans e.val
    have keep (e : T) (i : Fin n) : w (shift e i) = w i := by
      have eq : w ∘ e.val = w ∘ r.val := e.property.trans r.property.symm
      simpa [shift] using congrFun eq (r.val.symm i)
    let φ : T → ((a : A) → Equiv.Perm {i // w i = a}) := fun e a =>
      Equiv.Perm.subtypePerm (shift e) (fun i => by rw [keep])
    have inj : Function.Injective φ := by
      intro u v eq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have same : shift u (r.val i) = shift v (r.val i) :=
        congrArg Subtype.val (Equiv.congr_fun (congrFun eq (w (r.val i))) ⟨r.val i,rfl⟩)
      simpa [shift] using same
    have bound := Fintype.card_le_of_injective φ inj
    rw [Fintype.card_pi] at bound
    simp only [Fintype.card_perm] at bound
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.cast_prod]
    unfold hist
    exact_mod_cast bound
  · have h (e : Equiv.Perm (Fin n)) : w ∘ e ≠ z := fun eq => ht ⟨⟨e,eq⟩⟩
    simp only [h, if_false, Finset.sum_const_zero]
    exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

variable [Fintype Ω] {p : Ω → ℝ}

theorem exactMass [Fintype A] (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    {W : Ω → Fin n → A} (ex : Exchangeable p W) (w : Fin n → A) :
    (n.factorial:ℝ) * mass p W w ≤ ∏ a : A, ((hist w a).factorial : ℝ) := by
  calc
    _ = ∑ e : Equiv.Perm (Fin n), mass p W (w ∘ e) := by
      simp_rw [ex w]
      simp [Fintype.card_perm]
    _ ≤ ∑ u, p u * ∏ a : A, ((hist w a).factorial : ℝ) := by
      unfold mass
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro u _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (orbitFactorials w (W u)) (hp u))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      by_cases h : w ∘ e = W u
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

end
end ContinualLearning.Info
