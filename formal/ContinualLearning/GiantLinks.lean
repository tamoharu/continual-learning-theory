import ContinualLearning.Giant
import ContinualLearning.GiantTilts
import ContinualLearning.PredictionAchieve

namespace ContinualLearning.ER
open Real Filter Prediction
open scoped Classical

theorem shrinkFixed {b ρ y : ℝ} (hb : 0 < b) (hy : 0 < y) (hyρ : y < ρ)
    (hu : ρ < 1) (fixed : ρ = 1 - exp (-b*ρ)) :
    ∃ b' : ℝ, 0 < b' ∧ b' < b ∧ y = 1 - exp (-b'*y) := by
  have gap : exp (-b*y) < 1-y := by
    have s := secant hb hy hyρ
    rw [← fixed] at s
    apply lt_of_mul_lt_mul_left _ (hy.trans hyρ).le
    linarith
  have hpos : 0 < 1-y := sub_pos.mpr (hyρ.trans hu)
  refine ⟨-log (1-y)/y, div_pos (neg_pos.mpr (log_neg hpos (by linarith))) hy, ?_, ?_⟩
  · rw [div_lt_iff₀ hy]
    linarith [(lt_log_iff_exp_lt hpos).mpr gap]
  · rw [neg_mul, div_mul_cancel₀ _ hy.ne', neg_neg, Real.exp_log hpos]
    ring

theorem linkIdentity {n : ℕ} (hn : 1 < (n:ℝ)) (g : SimpleGraph (Fin n)) :
    (n-1:ℝ) * pairMean (linked g) + 1 = ∑ i, (Info.size g.Reachable i : ℝ) / n := by
  have eq (i : Fin n) : ∑ j, linked g i j = (Info.size g.Reachable i : ℝ) := by
    unfold linked Info.size
    rw [Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have diag (i : Fin n) : linked g i i = 1 := if_pos SimpleGraph.Reachable.rfl
  unfold pairMean
  simp_rw [eq, diag]
  have hp := sub_pos.mpr hn
  have hn' : 0 < (n:ℝ) := by linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_eq_mul_inv, ← Finset.sum_mul]
  field_simp
  ring

theorem linkLowerOfMean {n : ℕ} {Ω : Type} [Fintype Ω] {F : Ω → SimpleGraph (Fin n)}
    {μ : Ω → ℝ} {p : ℝ} (law : Law F μ p) (hn : 1 < (n:ℝ)) {a : ℝ}
    (lower : ∀ i : Fin n, a ≤ avg F μ (fun g => (Info.size g.Reachable i:ℝ) / (n:ℝ))) :
    n*a ≤ ((n:ℝ)-1) * avg F μ (fun g => pairMean (linked g)) + 1 := by
  calc
    _ = ∑ _ : Fin n, a := by simp
    _ ≤ ∑ i : Fin n, avg F μ (fun g => (Info.size g.Reachable i:ℝ)/(n:ℝ)) :=
      Finset.sum_le_sum (fun i _ => lower i)
    _ = _ := by
      unfold avg
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← linkIdentity hn]
      simp only [mul_add, mul_one, Finset.sum_add_distrib, law.total]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      ring

theorem giantLinks {b ρ : ℝ} (hb : 0 < b) (hp : 0 < ρ) (hu : ρ < 1)
    (fixed : ρ = 1 - Real.exp (-b*ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ {Ω : Type} [Fintype Ω]
    {G : Ω → SimpleGraph (Fin n)} {μ : Ω → ℝ} {p : ℝ},
    Law G μ p → p ∈ Set.Icc (0:ℝ) 1 → b-δ ≤ p * (n:ℝ) →
    ρ^2 - ε ≤ avg G μ (fun g => Prediction.pairMean (Prediction.linked g)) := by
  let t := min (ρ/2) (ε/5)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have hs : t ≤ ρ/2 := min_le_left _ _
  have he : t ≤ ε/5 := min_le_right _ _
  let r := ρ-t
  let y := ρ-t/2
  have hr : 0 < r := by unfold r; linarith
  have hry : r < y := by unfold r y; linarith
  have hyρ : y < ρ := by unfold y; linarith
  obtain ⟨b',hp',hlt,hfixed⟩ := shrinkFixed hb (hr.trans hry) hyρ hu fixed
  obtain ⟨a,d₁,d₂,c,ha,h1,h2,hc,e,u,v⟩ := tilts hp' hr hry (hyρ.trans hu) hfixed
  have lower := giantLower hr ha h1 h2 hc e u v t ht
  have aux : ρ^2 - 3*t ≤ r*(r-t) := by
    unfold r
    nlinarith [mul_le_mul_of_nonneg_right hu.le ht.le]
  have big : ∀ᶠ n : ℕ in atTop, 1/t+4 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  refine ⟨b-b', sub_pos.mpr hlt, ?_⟩
  filter_upwards [lower,big] with n hN hbig
  intro Ω _ G μ p law rate coeff
  rw [sub_sub_cancel] at coeff
  have hn : 1 < (n:ℝ) := by linarith [one_div_pos.mpr ht]
  have hnt := (div_lt_iff₀ ht).mp (show 1/t < (n:ℝ)-4 by linarith)
  have a' := linkLowerOfMean law hn (hN law rate coeff)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  nlinarith only [a', mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left he (sub_pos.mpr hn).le, sq_nonneg ρ, hnt, ht]

end ContinualLearning.ER
