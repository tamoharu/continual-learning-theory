import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

namespace ContinualLearning.Binary
abbrev Bit := ZMod 2
variable {V : Type} [AddCommGroup V] [Module Bit V]
variable (W : Submodule Bit V)

/-- Every unseen independent input admits a correction invisible on the observed span. -/
theorem separator {x : V} (hx : x ∉ W) :
    ∃ d : W.dualAnnihilator, d.val x = 1 := by
  have ne : W.mkQ x ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one Bit ne
  refine ⟨⟨f.comp W.mkQ, (Submodule.mem_dualAnnihilator _).mpr ?_⟩, hf⟩
  intro y hy
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy,
    map_zero]

theorem appendIndependent (w : Module.Dual Bit V) {x : V} (hx : x ∉ W) (y : Bit) :
    ∃ w' : Module.Dual Bit V, w' x = y ∧ ∀ z ∈ W, w' z = w z := by
  obtain ⟨d, hd⟩ := separator W hx
  refine ⟨w + (y - w x) • d.val, ?_, ?_⟩
  · simp [hd]
  · intro z hz
    simp [(Submodule.mem_dualAnnihilator _).mp d.property z hz]

-- Uniform compatible target = fixed completion w + uniform element of the annihilator.
variable [Fintype W.dualAnnihilator]
def hits (x : V) (target : Bit) : ℕ :=
  ∑ d : W.dualAnnihilator, if d.val x = target then 1 else 0

theorem outside {x : V} (hx : x ∉ W) (t : Bit) :
    2 * hits W x t = Fintype.card W.dualAnnihilator := by
  obtain ⟨d, hd⟩ := separator W hx
  let f : W.dualAnnihilator → ℕ := fun u : W.dualAnnihilator => if u.val x = t then 1 else 0
  have flip (u : W.dualAnnihilator) : f u + f (u + d) = 1 := by
    have fact : ∀ a b : Bit, (if a = b then 1 else 0 : ℕ) +
        (if a + 1 = b then 1 else 0) = 1 := by decide
    simpa [f, hd] using fact (u.val x) t
  change 2 * (∑ u, f u) = _
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.addRight d) f]
  rw [← Finset.sum_add_distrib]
  change (∑ u, (f u + f (u + d))) = _
  simp [flip]

-- t is the difference between a prediction and the chosen consistent completion.
theorem rankCount [Fintype V] [Fintype W] [DecidablePred (· ∈ W)] (t : V → Bit)
    (ok : ∀ x ∈ W, t x = 0) :
    2 * (∑ x, hits W x (t x)) =
    (2 ^ Module.finrank Bit V + 2 ^ Module.finrank Bit W) *
      Fintype.card W.dualAnnihilator := by
  have pt (x : V) : 2 * hits W x (t x) = Fintype.card W.dualAnnihilator +
      (if x ∈ W then Fintype.card W.dualAnnihilator else 0) := by
    by_cases h : x ∈ W
    · have z (d : W.dualAnnihilator) := (Submodule.mem_dualAnnihilator _).mp d.property x h
      simp [hits, z, ok x h, h, two_mul]
    · simp [outside W h, h]
  rw [Finset.mul_sum]
  simp_rw [pt]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have vc := Module.card_eq_pow_finrank (K := Bit) (V := V)
  have wc := Module.card_eq_pow_finrank (K := Bit) (V := W)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ← Fintype.card_subtype]
  simp [vc, wc, Bit, ZMod.card, add_mul]


-- The uniform parameterization used by hits is exactly the compatible target set.
def completions (w : Module.Dual Bit V) :
    W.dualAnnihilator ≃ {f : Module.Dual Bit V // ∀ x ∈ W, f x = w x} where
  toFun d := ⟨d.val + w, fun x hx => by
    simp [(Submodule.mem_dualAnnihilator _).mp d.property x hx]⟩
  invFun f := ⟨f.val - w, (Submodule.mem_dualAnnihilator _).mpr (by
    intro x hx
    simp [f.property x hx])⟩
  left_inv d := by apply Subtype.ext; exact add_sub_cancel_right _ _
  right_inv f := by apply Subtype.ext; exact sub_add_cancel _ _

/-- Even a nonlinear guess cannot beat a consistent answer on the uniform posterior. -/
theorem rankUpper [Fintype V] [Fintype W] [DecidablePred (· ∈ W)] (t : V → Bit) :
    2 * (∑ x, hits W x (t x)) ≤
    (2 ^ Module.finrank Bit V + 2 ^ Module.finrank Bit W) *
      Fintype.card W.dualAnnihilator := by
  rw [← rankCount W (fun _ => 0) (fun _ _ => rfl)]
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ W
  · unfold hits
    apply Finset.sum_le_sum
    intro d _
    rw [(Submodule.mem_dualAnnihilator _).mp d.property x hx, if_pos rfl]
    split <;> decide
  · have a := outside W hx (t x)
    have b := outside W hx 0
    omega

end ContinualLearning.Binary
