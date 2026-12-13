import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ContinualLearning
open Filter Topology
variable {I : Type} [Fintype I] [Nonempty I]

-- Finite positive support. t i is the product of future mean degree and block size.
theorem threshold (v t : I → ℝ) (hv : ∀ i, 0 < v i) (ht : ∀ i, 0 < t i)
    (total : ∑ i, v i = 1) :
    (∃ x ∈ Set.Ioc (0:ℝ) 1, x = 1 - ∑ i, v i * Real.exp (-t i * x)) ↔
      1 < ∑ i, v i * t i := by
  constructor
  · rintro ⟨x, ⟨hx, _⟩, eq⟩
    have strict : (∑ i, (v i - v i * t i * x)) <
        ∑ i, v i * Real.exp (-t i * x) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have h := Real.add_one_lt_exp (ne_of_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (ht i)) hx))
      linarith [mul_lt_mul_of_pos_left h (hv i)]
    rw [Finset.sum_sub_distrib, total, ← Finset.sum_mul] at strict
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith
  · intro large
    let f := fun x : ℝ => 1 - (∑ i, v i * Real.exp (-t i * x)) - x
    have zero : f 0 = 0 := by simp [f, total]
    have one : f 1 ≤ 0 := by
      have h : 0 ≤ ∑ i, v i * Real.exp (-t i * 1) :=
        Finset.sum_nonneg fun i _ => (mul_pos (hv i) (Real.exp_pos _)).le
      unfold f
      linarith
    have der : HasDerivAt f ((∑ i, v i * t i) - 1) 0 := by
      have h (i : I) : HasDerivAt (fun x : ℝ => v i * Real.exp (-t i * x))
          (-(v i * t i)) 0 := by
        simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-t i)).exp.const_mul (v i))
      simpa [f, Finset.sum_neg_distrib] using
        ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).const_sub 1).sub
          (hasDerivAt_id' (0:ℝ))
    have pos := der.tendsto_slope_zero_right.eventually
      (lt_mem_nhds (sub_pos.mpr large))
    have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨x, slope, hx, hx1⟩ := (pos.and
      ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and small)).exists
    have fx : 0 ≤ f x := by
      simp only [zero_add, zero, sub_zero, smul_eq_mul] at slope
      exact (pos_of_mul_pos_right slope (inv_nonneg.mpr hx.le)).le
    have cont : Continuous f := by unfold f; fun_prop
    obtain ⟨z, hz, fz⟩ := intermediate_value_Icc' hx1.le cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f 1) (f x) from ⟨one, fx⟩)
    exact ⟨z, ⟨hx.trans_le hz.1, hz.2⟩, (sub_eq_zero.mp fz).symm⟩

end ContinualLearning
