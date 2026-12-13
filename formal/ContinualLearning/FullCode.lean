import ContinualLearning.Task
import ContinualLearning.PredictionUnion

namespace ContinualLearning.ER
open Prediction
open scoped Classical

variable {n : ℕ} {Ω Ξ G S : Type} [Fintype Ω] [Fintype Ξ]
  {A : Ω → Net n} {μ : Ω → ℝ} {B : Ξ → Net n} {ν : Ξ → ℝ} {a b : ℝ}

private theorem linkLevel (law : Law A μ a) (g : ℕ) :
    level g (links A μ) = avg A μ (fun d => level g (pairMean (linked d))) := by
  unfold links level avg
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, law.total, one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem jointSuccess [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n) :
    success A μ B ν enc dec = ∑ w : Ω × Ξ, μ w.1 * ν w.2 * test enc dec (A w.1) (B w.2) := by
  unfold success avg
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem visible [Group G] {u v : Fin n → G} (D : Net n)
    (same : ∀ i j, D.Adj i j → u i * (u j)⁻¹ = v i * (v j)⁻¹) :
    transcript D u = transcript D v := by
  unfold transcript
  congr 1
  funext i j
  split
  · exact same i j ‹_›
  · rfl

/-- Even an unrestricted state cannot predict more than the union's connected pairs
plus chance on the remaining pairs. -/
theorem completeUpper [Group G] [Fintype G] (first : Law A μ a) (second : Law B ν b)
    (hn : 1 < n) (enc : Write S G n) (dec : Read S G n) :
    success A μ B ν enc dec ≤ level (Fintype.card G)
      (links (fun w : Ω × Ξ => A w.1 ⊔ B w.2) (fun w => μ w.1 * ν w.2)) := by
  have hn' : 1 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  rw [jointSuccess, linkLevel (first.union second)]
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ ((first.union second).nonnegative w)
  apply (edgeOptimal (G := G) (A w.1 ⊔ B w.2) hn').2
  intro i j u v h
  have ea := visible (u := u) (v := v) (A w.1)
    (fun k l e => h k l (SimpleGraph.sup_adj _ _ _ _ |>.mpr (.inl e)))
  have eb := visible (u := u) (v := v) (B w.2)
    (fun k l e => h k l (SimpleGraph.sup_adj _ _ _ _ |>.mpr (.inr e)))
  simp only [ea, eb]

/-- A single packet between phases attains the unrestricted optimum. -/
theorem completeLower (first : Law A μ a) (second : Law B ν b)
    (hn : 1 < n) (G : Type) [Group G] [Fintype G] :
    ∃ (enc : Write (Packet (Fin n) G) G n) (dec : Read (Packet (Fin n) G) G n),
    success A μ B ν enc dec = level (Fintype.card G)
      (links (fun w : Ω × Ξ => A w.1 ⊔ B w.2) (fun w => μ w.1 * ν w.2)) := by
  have hn' : 1 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨up, ok⟩ := twoStageAchievable (G := G) hn'
  refine ⟨up (fun i => (i,1)), fun s d => readPacket (up s d), ?_⟩
  rw [jointSuccess, linkLevel (first.union second)]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (μ w.1 * ν w.2 * ·) (ok (A w.1) (B w.2))

/-- Discard all first-phase data and recover the second graph's connected pairs. -/
theorem emptyLower (first : Law A μ a) (second : Law B ν b)
    (hn : 1 < n) (G : Type) [Group G] [Fintype G] :
    ∃ (enc : Write Unit G n) (dec : Read Unit G n),
    success A μ B ν enc dec = level (Fintype.card G) (links B ν) := by
  have hn' : 1 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨up, ok⟩ := existsUpdate (V := Fin n) (G := G)
  let enc : Write Unit G n := fun _ => ()
  let dec : Read Unit G n := fun _ d => readPacket (up (fun i => (i,1)) d)
  refine ⟨enc, dec, ?_⟩
  have onlyB (c d : Net n) : test enc dec c d = level (Fintype.card G) (pairMean (linked d)) := by
    have out : (fun i j h => dec (enc (transcript c h)) (transcript d h) i j) =
        interpolate (G := G) d := by
      funext i j h
      have eq : up (fun i => (i,1)) (transcript d h) = packet d h := by
        simpa only [emptyPacket, bot_sup_eq] using ok ⊥ d h
      simp only [dec, eq, readEq]
    unfold test
    rw [out]
    exact (edgeOptimal (G := G) d hn').1
  rw [linkLevel second]
  unfold success avg
  simp only [onlyB, ← Finset.sum_mul, first.total, one_mul]

end ContinualLearning.ER
