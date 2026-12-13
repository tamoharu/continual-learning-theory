import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Equiv.Basic

namespace ContinualLearning
open Equiv
variable {A : Type} [Fintype A] [DecidableEq A]

-- Uniform hidden permutation. Count hits exactly, without a floating point division.
theorem hiddenPerm (i y : A) :
    Fintype.card A * (∑ p : Perm A, if p i = y then 1 else 0 : ℕ) =
    Fintype.card (Perm A) := by
  have equal (z : A) :
      (∑ p : Perm A, if p i = y then 1 else 0 : ℕ) =
      ∑ p : Perm A, if p i = z then 1 else 0 := by
    have h := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap z y))
      (fun p : Perm A => if p i = z then 1 else 0 : Perm A → ℕ)
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff] using h
  calc
    _ = ∑ z : A, ∑ p : Perm A, if p i = z then 1 else 0 := by
      simp_rw [← equal]
      simp
    _ = _ := by rw [Finset.sum_comm]; simp

theorem onlyFirst (p : Perm A) (i guess : A) :
    Fintype.card A * (∑ q : Perm A, if q (p i) = guess then 1 else 0 : ℕ) =
      Fintype.card (Perm A) := hiddenPerm (p i) guess

theorem onlySecond (q : Perm A) (i guess : A) :
    Fintype.card A * (∑ p : Perm A, if q (p i) = guess then 1 else 0 : ℕ) =
      Fintype.card (Perm A) := by
  simp_rw [q.apply_eq_iff_eq_symm_apply]
  exact hiddenPerm i (q.symm guess)

end ContinualLearning
