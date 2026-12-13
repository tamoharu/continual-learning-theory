import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ContinualLearning
section Update
variable {K V Y : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y]

/-- Rank-one update. In characteristic two, subtraction becomes addition. -/
def put (w : V →ₗ[K] Y) (v : Module.Dual K V) (x : V) (y : Y) : V →ₗ[K] Y :=
  w + v.smulRight (y - w x)

theorem putCorrect (w : V →ₗ[K] Y) (v : Module.Dual K V) (x : V) (y : Y)
    (hx : v x = 1) : put w v x y x = y := by simp [put, hx]

theorem putKeeps (w : V →ₗ[K] Y) (v : Module.Dual K V) (x : V) (y : Y)
    (z : V) (hz : v z = 0) : put w v x y z = w z := by simp [put, hz]

/-- P is the residual map. Use v = a ∘ P to select a normalized pivot. -/
theorem extendKernel (P : V →ₗ[K] V) (a : Module.Dual K V) (x : V)
    (pivot : a (P x) = 1) (z : V) :
    put P (a.comp P) x 0 z = 0 ↔ ∃ c : K, P (z - c • x) = 0 := by
  constructor
  · intro h
    exact ⟨a (P z), by simpa [put, sub_eq_add_neg] using h⟩
  · rintro ⟨c, h⟩
    rw [map_sub, map_smul, sub_eq_zero] at h
    simp [put, h, pivot]

theorem stillProjection (P : V →ₗ[K] V) (a : Module.Dual K V) (x : V)
    (idem : ∀ z, P (P z) = P z) (pivot : a (P x) = 1) (z : V) :
    let Q := put P (a.comp P) x 0
    Q (Q z) = Q z := by
  simp [put, idem, pivot]

theorem preservePast (P : V →ₗ[K] V) (a : Module.Dual K V) (w : V →ₗ[K] Y)
    (x : V) (y : Y) (z : V) (hz : P z = 0) :
    put w (a.comp P) x y z = w z :=
  putKeeps _ _ _ _ _ (by simp [hz])

end Update

-- The two worlds keep e₂ and e₁+e₂ respectively, but require the same edit e₁ ↦ e₂.
theorem incompatibleCorrection (w : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (edit : w (1,0) = (0,1)) (keep : w (0,1) = (0,1)) :
    w (1,1) ≠ (1,1) := by
  rw [show ((1,1) : ℝ × ℝ) = (1,0) + (0,1) by simp, map_add, edit, keep]
  intro h
  have := congrArg Prod.fst h
  simp at this

theorem jointMinimum (a x : ℝ) (ha : 0 < a) :
    let loss := fun z : ℝ => a/2 * (z-1)^2 + z^2/2
    loss (a/(a+1)) ≤ loss x := by
  dsimp
  have pos : 0 < a+1 := by linarith
  field_simp
  nlinarith [mul_nonneg pos.le (sq_nonneg ((a+1)*x-a))]

theorem worstError (x : ℝ) : 1/5 ≤ max |x - 1/2| |x - 9/10| := by
  have h := (le_abs_self (x - 1/2)).trans (le_max_left _ |x - 9/10|)
  have k := (neg_le_abs (x - 9/10)).trans (le_max_right |x - 1/2| _)
  linarith

end ContinualLearning
