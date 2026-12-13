import ContinualLearning.RandomGraphLimit

/-! Edge probabilities for one sparse graph and for the union of two independent graphs. -/
namespace ContinualLearning.ER
open Filter Topology
noncomputable section

def sparse (a : ℝ) (n : ℕ) : ℝ := a / ((n:ℝ) - 1)

def combined (a b : ℝ) (n : ℕ) : ℝ :=
  sparse a n + sparse b n - sparse a n * sparse b n

lemma sparse_valid (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, sparse a n ∈ Set.Icc (0:ℝ) 1 :=
  sparseValid a ha

lemma sparse_lim (a : ℝ) :
    Tendsto (fun n => sparse a n * ((n:ℝ) - 1)) atTop (𝓝 a) :=
  sparseLimit a

lemma combined_valid (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ n in atTop, combined a b n ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [sparse_valid a ha, sparse_valid b hb] with n ⟨a0,a1⟩ ⟨b0,b1⟩
  unfold combined
  constructor <;> nlinarith

lemma combined_lim (a b : ℝ) :
    Tendsto (fun n => combined a b n * ((n:ℝ) - 1)) atTop (𝓝 (a+b)) := by
  have lim := ((sparse_lim a).add (sparse_lim b)).sub ((sparseProb a).mul (sparse_lim b))
  rw [zero_mul, sub_zero] at lim
  apply lim.congr
  intro n
  unfold combined sparse
  ring

end
end ContinualLearning.ER
