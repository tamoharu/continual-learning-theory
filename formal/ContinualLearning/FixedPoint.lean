import ContinualLearning.Threshold

/-! The maximal fixed point used for the component fraction exists for every
parameter. Its strictly positive branch starts above mean degree one. -/
namespace ContinualLearning.ER
open Real

theorem existsMaximal (b : ℝ) :
    ∃ ρ ∈ Set.Icc (0:ℝ) 1, ρ = 1 - Real.exp (-b*ρ) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ := by
  let F := fun x : ℝ => 1 - exp (-b*x)
  let S := Set.Icc (0:ℝ) 1 ∩ {x | x = F x}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq continuous_id
    (show Continuous F by unfold F; fun_prop))
  have hz : S.Nonempty := ⟨0, by simp [S,F]⟩
  obtain ⟨ρ,hρ,hmax⟩ := hc.exists_isMaxOn hz continuousOn_id
  exact ⟨ρ,hρ.1,hρ.2,fun _ hx h => hmax ⟨hx,h⟩⟩

theorem supercritical {b ρ : ℝ} (hb : 1 < b)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ) :
    0 < ρ := by
  have h : ∃ x ∈ Set.Ioc (0:ℝ) 1, x = 1 - exp (-b*x) := by
    simpa using (threshold (fun _ : Unit => 1) (fun _ => b)
      (fun _ => zero_lt_one) (fun _ => zero_lt_one.trans hb) (by simp)).mpr (by simpa)
  obtain ⟨x,⟨hx,h1⟩,e⟩ := h
  exact hx.trans_le (maximal x ⟨hx.le,h1⟩ e)

theorem supercritical_iff {b ρ : ℝ} (fixed : ρ = 1 - exp (-b*ρ))
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ) :
    0 < ρ ↔ 1 < b := by
  refine ⟨fun h => ?_, fun hb => supercritical hb maximal⟩
  have e : -b*ρ ≠ 0 := by
    intro z
    rw [z,exp_zero] at fixed
    linarith
  apply lt_of_mul_lt_mul_right _ h.le
  linarith [add_one_lt_exp e]

/-- More edges strictly improve the limiting connected fraction exactly
when the larger degree is supercritical. -/
theorem fixed_strict {b c ρ σ : ℝ} (bc : b < c) (hc : 1 < c) (hρ : 0 ≤ ρ)
    (fixed : ρ = 1 - exp (-b*ρ))
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-c*x) → x ≤ σ) :
    ρ < σ := by
  rcases hρ.eq_or_lt with z|h
  · exact z ▸ supercritical hc maximal
  let F := fun x : ℝ => 1 - exp (-c*x) - x
  have h1 : ρ ≤ 1 := by linarith [exp_pos (-b*ρ)]
  have hF : 0 < F ρ := by
    unfold F
    linarith [exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg bc) h)]
  have cont : Continuous F := by unfold F; fun_prop
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' h1 cont.continuousOn
    (show 0 ∈ Set.Icc (F 1) (F ρ) from ⟨by unfold F; linarith [exp_pos (-c*1)],hF.le⟩)
  have lt := hx.1.lt_of_ne (by rintro rfl; exact hF.ne' e)
  exact lt.trans_le (maximal x ⟨h.le.trans hx.1,hx.2⟩ (sub_eq_zero.mp e).symm)

end ContinualLearning.ER
