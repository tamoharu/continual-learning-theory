import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

namespace ContinualLearning.Maps
variable {I : Type} [Fintype I]

noncomputable def total (I : Type) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem dimension (i : I) : Module.finrank ℝ (total I).ker = Fintype.card I - 1 := by
  classical
  have onto : Function.Surjective (total I) := by
    intro y
    refine ⟨fun j => if j = i then y else 0, ?_⟩
    change (∑ j, if j = i then y else 0) = y
    simp
  have h := (total I).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self,
    Module.finrank_pi] at h
  omega

noncomputable def defect (P : I → I → ℝ) (j : I) := (∑ i, P i j) - 1

/-- Exactly the zero-sum vectors can be column defects if only row sums are fixed. -/
theorem defectRange (i : I) (v : I → ℝ) :
    (∃ P : I → I → ℝ, (∀ r, ∑ j, P r j = 1) ∧ defect P = v) ↔
      v ∈ (total I).ker := by
  classical
  rw [LinearMap.mem_ker]
  change _ ↔ ∑ j, v j = 0
  constructor
  · rintro ⟨P, rows, rfl⟩
    unfold defect
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp [rows]
  · intro h
    refine ⟨fun r j => (if j = r then 1 else 0) + (if r = i then v j else 0), ?_, ?_⟩
    · intro r
      by_cases hr : r = i <;> simp [hr, Finset.sum_add_distrib, h]
    · funext j
      simp [defect, Finset.sum_add_distrib]

theorem permInvisible [DecidableEq I] (p : Equiv.Perm I) :
    defect (fun i j => if p i = j then 1 else 0) = 0 := by
  funext j
  simp [defect, p.apply_eq_iff_eq_symm_apply]

end ContinualLearning.Maps
