import ContinualLearning.RandomGraphBridge
import ContinualLearning.Exchange

namespace ContinualLearning.ER
open scoped Classical
open Finset
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω]
variable {G : Ω → SimpleGraph (Fin n)} {μ : Ω → ℝ} {p : ℝ}

theorem size_eq_card (g : SimpleGraph (Fin n)) (i : Fin n) :
    Info.size g.Reachable i = (cluster g univ {i}).card := by
  rw [cluster_univ]
  exact Fintype.card_subtype _

theorem small_eq (law : Law G μ p) (K : ℕ) (i : Fin n) :
    (∑ w, if Info.size (G w).Reachable i ≤ K then μ w else 0) = small p K 1 (n-1) := by
  simpa [avg, isSmall, size_eq_card, mul_ite] using smallOn law K (mem_univ i)

theorem overflow_eq (law : Law G μ p) (K : ℕ) :
    Info.overflow μ (fun w => (G w).Reachable) K = n * tail n p K := by
  have eq (i : Fin n) : (∑ w, if K < Info.size (G w).Reachable i then μ w else 0) =
      tail n p K := by
    unfold tail
    rw [← small_eq law K i, ← law.total, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    by_cases h : K < Info.size (G w).Reachable i
    · simp [h, h.not_ge]
    · simp [h, not_lt.mp h]
  simp [Info.overflow, eq]

lemma outsideCluster (g : SimpleGraph (Fin n)) (x y : Fin n)
    (hxy : ¬g.Reachable x y) :
    cluster g (univ \ cluster g univ {x}) {y} = cluster g univ {y} := by
  let D := univ \ cluster g univ {x}
  have inD (i : Fin n) (e : g.Reachable y i) : i ∈ D := by
    simp [D,cluster_univ]
    exact fun h => hxy (h.trans e.symm)
  have imp {i : Fin n} (w : g.Walk i y) : Visit g D {y} i := by
      clear hxy
      clear_value D
      induction w with
      | nil => exact .seed (by simp)
      | cons e r ih =>
        exact .step (ih inD) e.symm (inD _ (SimpleGraph.Reachable.symm ⟨.cons e r⟩))
  have rev (i : Fin n) (v : Visit g D {y} i) : g.Reachable y i := by
    induction v with
    | seed a => rw [mem_singleton.mp a]
    | step _ e _ ih => exact ih.trans e.reachable
  rw [cluster_univ y]
  ext i
  simp only [cluster,mem_filter, mem_univ,true_and]
  exact ⟨fun h => rev i h.2, fun e => ⟨inD i e, imp (Classical.choice e).reverse⟩⟩

def nextPay (K : ℕ) (D : Finset (Fin n)) (g : SimpleGraph (Fin n)) : ℝ :=
  1 - (∑ j ∈ D, (1 - isSmall K D j g)) / ((n:ℝ) - 1)

lemma nextLocal (K : ℕ) (D : Finset (Fin n)) : LocalOn D (nextPay K D) := by
  intro g h e
  have eq (i : Fin n) (hi : i ∈ D) : (1 - isSmall K D i g) = 1 - isSmall K D i h := by
    unfold isSmall
    rw [clusterLocal (singleton_subset_iff.mpr hi) e]
  unfold nextPay
  rw [sum_congr rfl eq]

lemma nextAvg (law : Law G μ p) (K : ℕ) (D : Finset (Fin n)) :
    avg G μ (nextPay K D) = nextSmall n p K D.card := by
  have e : (∑ w, μ w * ∑ j ∈ D, (1 - isSmall K D j (G w))) =
      (D.card:ℝ) * (1 - small p K 1 (D.card - 1)) := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_congr rfl
    intro j hj
    simp only [mul_sub,mul_one,sum_sub_distrib,law.total]
    rw [← smallOn law K hj]
    rfl
  unfold avg nextPay nextSmall
  simp only [mul_sub,mul_one,div_eq_mul_inv, ← mul_assoc]
  rw [sum_sub_distrib, law.total, ← Finset.sum_mul, e]
  ring


lemma outsideSum (g : SimpleGraph (Fin n)) (i : Fin n) (K : ℕ)
    (hi : (cluster g univ {i}).card ≤ K) :
    let D := univ \ cluster g univ {i}
    (∑ j ∈ D, (1 - isSmall K D j g)) =
      ∑ j ∈ univ.erase i, (1 - isSmall K univ j g) := by
  let D := univ \ cluster g univ {i}
  have sub : D ⊆ univ.erase i := by
    intro j hj
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨by
      rintro rfl
      simp [cluster_univ] at b, a⟩
  calc
    _ = ∑ j ∈ D, (1 - isSmall K univ j g) := by
      apply sum_congr rfl
      intro j hj
      have h : ¬g.Reachable i j := by simpa [D,cluster_univ] using hj
      unfold isSmall
      rw [outsideCluster g i j h]
    _ = _ := by
      apply sum_subset sub
      intro j _ hj
      have h : g.Reachable i j := by simpa [D,cluster_univ] using hj
      have e : cluster g univ {j} = cluster g univ {i} := by
        rw [cluster_univ, cluster_univ]
        exact filter_congr fun z _ => ⟨h.trans, h.symm.trans⟩
      simp [isSmall, e, hi]

lemma otherCard (i : Fin n) : ((univ.erase i).card : ℝ) = (n:ℝ)-1 := by
  have h : 1 ≤ n := by have := i.isLt; omega
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub h, Nat.cast_one]

lemma pairCount (g : SimpleGraph (Fin n)) (i : Fin n) (K : ℕ) (hn : 1 < n) :
    (∑ j ∈ univ.erase i, if K < Info.size g.Reachable i ∧ K < Info.size g.Reachable j
      then (1:ℝ) else 0) =
    ((n:ℝ)-1) * (1 - isSmall K univ i g) -
      (∑ j ∈ univ.erase i, isSmall K univ j g) +
      ((n:ℝ)-1) * reward (nextPay K) K univ {i} g := by
  have c : (∑ _ ∈ univ.erase i, (1:ℝ)) = n-1 := by rw [sum_const, nsmul_eq_mul, otherCard, mul_one]
  by_cases h : (cluster g univ {i}).card ≤ K
  · simp only [size_eq_card, not_lt.mpr h, false_and, if_false, sum_const_zero]
    rw [reward, if_pos h, nextPay, outsideSum g i K h, sum_sub_distrib, c]
    have small_i : isSmall K univ i g = 1 := if_pos h
    rw [small_i]
    have den : (n:ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp
    ring
  · have he (j : Fin n) :
        (if K < Info.size g.Reachable i ∧ K < Info.size g.Reachable j then (1:ℝ) else 0)
          = 1 - isSmall K univ j g := by
      by_cases h' : (cluster g univ {j}).card ≤ K
      · simp [isSmall,size_eq_card,h',not_lt.mpr h']
      · simp [isSmall,size_eq_card,h',lt_of_not_ge h,lt_of_not_ge h']
    simp_rw [he]
    rw [sum_sub_distrib, c, reward, if_neg h, show isSmall K univ i g = 0 from if_neg h]
    ring

theorem pair_avg_eq (law : Law G μ p) (K : ℕ) (i : Fin n) (hn : 1 < n) :
    (∑ j ∈ univ.erase i, ∑ w, if K < Info.size (G w).Reachable i ∧
        K < Info.size (G w).Reachable j then μ w else 0) =
      ((n:ℝ)-1) * pairTail n p K := by
  have m (j : Fin n) : (∑ w, μ w * isSmall K univ j (G w)) = small p K 1 (n-1) := by
    simpa [avg] using smallOn law K (mem_univ j)
  have joint : (∑ w, μ w * reward (nextPay K) K univ {i} (G w)) =
      explore p (nextSmall n p K) K 1 (n-1) := by
    have h := exploreGraph law (nextPay K) _ (nextLocal K) (nextAvg law K)
      K (singleton_subset_iff.mpr (mem_univ i))
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_univ i)), card_singleton,
      card_univ, Fintype.card_fin] at h
    exact h
  have sec : (∑ w, μ w * (∑ j ∈ univ.erase i, isSmall K univ j (G w))) =
      ((n:ℝ)-1) * small p K 1 (n-1) := by
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [m]
    rw [sum_const,nsmul_eq_mul,otherCard]
  rw [sum_comm]
  calc
    _ = ∑ w, (((n:ℝ)-1) * μ w - ((n:ℝ)-1) * (μ w * isSmall K univ i (G w)) -
        μ w * (∑ j ∈ univ.erase i, isSmall K univ j (G w)) +
        ((n:ℝ)-1) * (μ w * reward (nextPay K) K univ {i} (G w))) := by
        apply sum_congr rfl
        intro w _
        have h := congrArg (fun x : ℝ => μ w * x) (pairCount (G w) i K hn)
        simp only [mul_sum, mul_ite, mul_one, mul_zero] at h
        rw [h]
        ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
        ← mul_sum,law.total, m, sec, joint, pairTail]
      ring

end
end ContinualLearning.ER
