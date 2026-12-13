import ContinualLearning.Task
import ContinualLearning.GiantLinks
import ContinualLearning.RandomGraphUpper

/-! Connectivity of a uniformly chosen pair of distinct vertices at a limiting mean degree. -/
namespace ContinualLearning.ER
open Filter Topology Prediction

theorem linkLimit (p : ℕ → ℝ) (b ρ : ℝ)
    (hp : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1)
    (lim : Tendsto (fun n => p n * ((n:ℝ)-1)) atTop (𝓝 b))
    (hb : 0 ≤ b) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (fixed : ρ = 1 - Real.exp (-b*ρ))
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type} [Fintype Ω] (G : Ω → Net n) (μ : Ω → ℝ),
      Law G μ (p n) → |links G μ - ρ^2| ≤ ε := by
  have hi := linkedUpper p b ρ hp lim hρ maximal ε hε
  rcases hρ.1.eq_or_lt with h0|hpos
  · subst ρ
    filter_upwards [hi, eventually_gt_atTop 1] with n upper hn
    intro Ω _ G μ law
    have hcard : 1 < (Fintype.card (Fin n):ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast hn
    have nonneg : 0 ≤ links G μ := by
      apply Finset.sum_nonneg
      intro w _
      apply mul_nonneg (law.nonnegative w)
      have h := pairMono (f := fun _ _ => 0) (g := linked (G w)) hcard
        (fun i j _ => by unfold linked; split <;> norm_num)
      simpa only [show pairMean (fun _ _ : Fin n => 0) = 0 by simp [pairMean]] using h
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero, abs_of_nonneg nonneg]
    simpa [links] using upper G μ law
  · have hb' : 0 < b := hb.lt_of_ne (by
      rintro rfl
      simp at fixed
      linarith)
    have h1 : ρ < 1 := by linarith [Real.exp_pos (-b*ρ)]
    obtain ⟨δ,hδ,lo⟩ := giantLinks hb' hpos h1 fixed ε hε
    filter_upwards [hi, lo, hp, lim.eventually_const_lt (sub_lt_self b hδ)]
      with n upper lower valid coeff
    intro Ω _ G μ law
    have coeff' : b - δ ≤ p n * n := by nlinarith [valid.1]
    have below : ρ^2 - ε ≤ links G μ := lower law valid coeff'
    have above : links G μ ≤ ρ^2 + ε := upper G μ law
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end ContinualLearning.ER
