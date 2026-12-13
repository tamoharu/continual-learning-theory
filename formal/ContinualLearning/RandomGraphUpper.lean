import ContinualLearning.RandomGraphPairs
import ContinualLearning.RandomGraphLimit
import ContinualLearning.PredictionAchieve

namespace ContinualLearning.ER
open Filter Topology Finset Prediction
open scoped Classical
noncomputable section

variable {n : ℕ} {Ω : Type} [Fintype Ω]
variable {G : Ω → SimpleGraph (Fin n)} {μ : Ω → ℝ} {p : ℝ}

def both (K : ℕ) (i j : Fin n) (g : SimpleGraph (Fin n)) : ℝ :=
  if K < Info.size g.Reachable i ∧ K < Info.size g.Reachable j then 1 else 0

lemma linkedCut (K : ℕ) (i : Fin n) (g : SimpleGraph (Fin n)) :
    (∑ j ∈ univ.erase i, linked g i j) ≤
    (∑ j ∈ univ.erase i, both K i j g) + K := by
  by_cases h : K < Info.size g.Reachable i
  · apply le_add_of_le_of_nonneg _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro j _
    by_cases e : g.Reachable i j
    · have size : Info.size g.Reachable j = Info.size g.Reachable i := by
        rw [size_eq_card, size_eq_card, cluster_univ, cluster_univ]
        congr 1
        exact filter_congr (fun k _ => ⟨e.trans,e.symm.trans⟩)
      simp [linked, both, e, size, h]
    · simp [linked, e, both]; split <;> norm_num
  · have eq : (∑ j, linked g i j) = (Info.size g.Reachable i : ℝ) := by
      unfold linked Info.size
      rw [Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [sum_erase_eq_sub (mem_univ i), eq]
    have bound : (Info.size g.Reachable i : ℝ) ≤ K := by exact_mod_cast not_lt.mp h
    simp [both,h,linked]
    linarith

lemma linkedBound (law : Law G μ p) (hn : 1 < n) (K : ℕ) :
    avg G μ (fun g => pairMean (linked g)) ≤ pairTail n p K + K / ((n:ℝ)-1) := by
  have per (i : Fin n) :
      (∑ w, μ w * ∑ j ∈ univ.erase i, linked (G w) i j) ≤
        ((n:ℝ)-1) * pairTail n p K + K := by
    calc
      _ ≤ (∑ w, μ w * ((∑ j ∈ univ.erase i, both K i j (G w)) + K)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (linkedCut K i _) (law.nonnegative w)
      _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, law.total, one_mul, mul_sum]
        rw [sum_comm]
        simpa [both,mul_ite] using congrArg (fun r : ℝ => r + K) (pair_avg_eq law K i hn)
  have num : avg G μ (fun g => pairMean (linked g)) =
      (∑ i, ∑ w, μ w * ∑ j ∈ univ.erase i, linked (G w) i j) /
      ((n:ℝ)*(n-1:ℝ)) := by
    unfold avg pairMean
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, ← mul_sum,
      mul_div_assoc', Fintype.card_fin]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro w _
    ring
  have pos : 1 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have mp : 0 < (n:ℝ)-1 := by linarith
  rw [num, div_le_iff₀ (mul_pos np mp)]
  apply (sum_le_sum (s:=univ) (fun i _ => per i)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  exact le_of_eq (by ring)

theorem linkedUpper (p : ℕ → ℝ) (b ρ : ℝ)
    (hp : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1)
    (lim : Tendsto (fun n => p n * ((n:ℝ)-1)) atTop (𝓝 b))
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type} [Fintype Ω] (G : Ω → SimpleGraph (Fin n)) (μ : Ω → ℝ),
      Law G μ (p n) → avg G μ (fun g => pairMean (linked g)) ≤ ρ^2 + ε := by
  obtain ⟨K,hK⟩ := (pairGeneral p b ρ hp lim hρ maximal (ε/2) (half_pos hε)).exists
  filter_upwards [hK, (sparseProb K).eventually_lt_const (half_pos hε), eventually_gt_atTop 1]
    with n pair tiny big
  intro Ω _ G μ law
  exact (linkedBound law big K).trans (by linarith)

end
end ContinualLearning.ER
