import ContinualLearning.Bound
import ContinualLearning.PredictionUnion
import ContinualLearning.Sparse

/-!
Condition the joint experiment (independent graphs, uniformly chosen ordered
distinct vertices, uniform labels) on the query being absent from both graphs.
The bias bound holds for every encoder and decoder, independently of memory.
-/
namespace ContinualLearning.ER
open Prediction Finset Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ} {Ω Ξ S G : Type} [Fintype Ω] [Fintype Ξ]
variable (A : Ω → Net n) (μ : Ω → ℝ) (B : Ξ → Net n) (ν : Ξ → ℝ)

abbrev Query (n : ℕ) := Net n → Net n → Fin n → Fin n → ℝ

def queries (f : Query n) : ℝ :=
  ∑ w : Ω × Ξ, μ w.1 * ν w.2 * pairMean (f (A w.1) (B w.2))

def unseen (f : Query n) : Query n :=
  fun a b i j => if (a ⊔ b).Adj i j then 0 else f a b i j

def hits [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n) : Query n :=
  fun a b => score (fun i j h => dec (enc (transcript a h)) (transcript b h) i j)

/-- Conditional success probability. Its denominator is the probability
that neither graph contained the sampled pair. -/
def unseenSuccess [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n) : ℝ :=
  queries A μ B ν (unseen (hits enc dec)) / queries A μ B ν (unseen 1)

lemma queries_hits [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n) :
    queries A μ B ν (hits enc dec) = success A μ B ν enc dec := by
  unfold queries success avg test hits
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro z _
  ring

lemma queries_sub (f g : Query n) :
    queries A μ B ν (f - g) = queries A μ B ν f - queries A μ B ν g := by
  unfold queries pairMean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [Pi.sub_apply, sum_sub_distrib]
  ring

lemma queries_zero : queries A μ B ν 0 = 0 := by simp [queries, pairMean]

variable {A μ B ν} {a b : ℝ}

lemma queries_mono (hn : 1 < n) (first : Law A μ a) (second : Law B ν b)
    {f g : Query n} (h : ∀ x y i j, f x y i j ≤ g x y i j) :
    queries A μ B ν f ≤ queries A μ B ν g := by
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (first.union second |>.nonnegative w)
  apply pairMono
  · rw [Fintype.card_fin]
    exact_mod_cast hn
  exact fun i j _ => h _ _ i j

lemma unseen_mass (hn : 1 < n) (first : Law A μ a) (second : Law B ν b) :
    queries A μ B ν (unseen 1) = 1 - (a + b - a*b) := by
  let u := first.union second
  have hn' : 1 < (Fintype.card (Fin n):ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast hn
  let p := 1 - (a + b - a*b)
  let f := fun i j => ∑ w : Ω × Ξ, μ w.1 * ν w.2 * unseen 1 (A w.1) (B w.2) i j
  have eq (i j : Fin n) (ne : i ≠ j) : f i j = p := by
    have prob := splitEdge u i j ne (fun _ => 1) (fun _ => 0) (by
      intro c hc
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl <;> intros <;> rfl)
    simpa [avg, f, unseen, p, u.total] using prob
  have mean : queries A μ B ν (unseen 1) = pairMean f :=
    commutePairs (fun w : Ω × Ξ => μ w.1 * ν w.2)
      (fun i j w => unseen 1 (A w.1) (B w.2) i j)
  have c : pairMean (fun _ _ : Fin n => p) = p := by
    simpa using pairLinear (fun _ _ : Fin n => 0) (fun _ _ => 0) 0 0 p hn'
  rw [mean]
  change pairMean f = p
  exact (le_antisymm
    (pairMono (g := fun _ _ => p) hn' fun i j ne => (eq i j ne).le)
    (pairMono hn' fun i j ne => (eq i j ne).ge)).trans c

lemma queries_one (hn : 1 < n) (first : Law A μ a) (second : Law B ν b) :
    queries A μ B ν 1 = 1 := by
  have hn' : 1 < (Fintype.card (Fin n):ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast hn
  have c : pairMean (fun _ _ : Fin n => 1) = 1 := by
    simpa using pairLinear (fun _ _ : Fin n => 0) (fun _ _ => 0) 0 0 1 hn'
  change (∑ w : Ω × Ξ, μ w.1 * ν w.2 * pairMean (fun _ _ : Fin n => 1)) = 1
  simp only [c, mul_one]
  exact (first.union second).total

lemma hits_range [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n)
    (x y : Net n) (i j : Fin n) : hits enc dec x y i j ∈ Set.Icc (0:ℝ) 1 := by
  unfold hits score accuracy
  constructor
  · apply sum_nonneg
    intro w _
    split <;> positivity
  · have pos : (0:ℝ) < Fintype.card (Fin n → G) := by exact_mod_cast Fintype.card_pos
    calc
      _ ≤ ∑ _ : Fin n → G, 1 / (Fintype.card (Fin n → G):ℝ) := by
        apply sum_le_sum
        intro w _
        split
        · exact le_rfl
        · positivity
      _ = 1 := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']

lemma unseen_bias {p u s : ℝ} (hp : p < 1) (h0 : 0 ≤ u) (h1 : u ≤ 1-p)
    (h2 : u ≤ s) (h3 : s-u ≤ p) : |u/(1-p) - s| ≤ p := by
  have nonneg : 0 ≤ p := by linarith
  have pos := sub_pos.mpr hp
  have lo := div_nonneg h0 pos.le
  have hi := (div_le_one pos).mpr h1
  have eq := div_mul_cancel₀ u pos.ne'
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Uniform finite bound for an arbitrary bounded query statistic. -/
theorem unseen_query (hn : 1 < n) (first : Law A μ a) (second : Law B ν b)
    (hp : a+b-a*b < 1) (f : Query n) (hf : ∀ x y i j, f x y i j ∈ Set.Icc (0:ℝ) 1) :
    |queries A μ B ν (unseen f) / queries A μ B ν (unseen 1) - queries A μ B ν f|
      ≤ a+b-a*b := by
  have h := unseen_mass hn first second
  have zero := queries_zero A μ B ν
  rw [h]
  apply unseen_bias hp
  · rw [← zero]
    apply queries_mono hn first second
    intro x y i j
    simp only [Pi.zero_apply, unseen]
    split
    · exact le_rfl
    · exact (hf x y i j).1
  · rw [← h]
    apply queries_mono hn first second
    intro x y i j
    simp only [Pi.one_apply, unseen]
    split
    · exact le_rfl
    · exact (hf x y i j).2
  · apply queries_mono hn first second
    intro x y i j
    unfold unseen
    split
    · exact (hf x y i j).1
    · exact le_rfl
  · have edge : queries A μ B ν (1 - unseen 1) = a+b-a*b := by
      rw [queries_sub, queries_one hn first second, h]
      ring
    rw [← edge, ← queries_sub]
    apply queries_mono hn first second
    intro x y i j
    simp only [Pi.sub_apply, Pi.one_apply, unseen]
    split
    · simpa using (hf x y i j).2
    · simp

/-- The conditioning cost is bounded by the probability that either period
showed the query. Neither the algorithm nor the retained state is restricted. -/
theorem unseenBound [Group G] [Fintype G] (hn : 1 < n)
    (first : Law A μ (sparse a n)) (second : Law B ν (sparse b n))
    (hp : combined a b n < 1) (enc : Write S G n) (dec : Read S G n) :
    |unseenSuccess A μ B ν enc dec - success A μ B ν enc dec| ≤ combined a b n := by
  unfold unseenSuccess
  rw [← queries_hits]
  exact unseen_query hn first second hp _ (hits_range enc dec)

/-- In particular, even for varying groups and state spaces, removing directly
observed queries has a uniformly vanishing effect. -/
theorem unseenUniform (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω Ξ S G : Type} [Fintype Ω] [Fintype Ξ] [Group G] [Fintype G]
      {A : Ω → Net n} {μ : Ω → ℝ} {B : Ξ → Net n} {ν : Ξ → ℝ},
      Law A μ (sparse a n) → Law B ν (sparse b n) →
      ∀ (enc : Write S G n) (dec : Read S G n),
        |unseenSuccess A μ B ν enc dec - success A μ B ν enc dec| ≤ ε := by
  filter_upwards [eventually_gt_atTop 1, (sparseProb (a+b)).eventually_lt_const
    (lt_min zero_lt_one he), sparse_valid a ha, sparse_valid b hb] with n hn small va vb
  intro Ω Ξ S G _ _ _ _ A μ B ν first second enc dec
  have le : combined a b n ≤ (a+b)/((n:ℝ)-1) := by
    rw [add_div]
    exact sub_le_self _ (mul_nonneg va.1 vb.1)
  obtain ⟨low,tiny⟩ := lt_min_iff.mp (le.trans_lt small)
  exact (unseenBound hn first second low enc dec).trans tiny.le

end
end ContinualLearning.ER
