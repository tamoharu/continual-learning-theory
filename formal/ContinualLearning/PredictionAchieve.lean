import ContinualLearning.PredictionPairs
import ContinualLearning.Graph

namespace ContinualLearning.Prediction
open scoped Classical
variable {V G : Type} [Group G] (A : SimpleGraph V)

/-- Any deterministic estimator using just the labelled edges and endpoints. -/
def EdgeBlind (guess : V → V → (V → G) → G) :=
  ∀ i j u v, (∀ a b, A.Adj a b → u a * (u b)⁻¹ = v a * (v b)⁻¹) →
    guess i j u = guess i j v

noncomputable def interpolate (i j : V) (H : V → G) : G :=
  if A.Reachable i j then H i * (H j)⁻¹ else 1

theorem interpolateBlind : EdgeBlind A (interpolate (G := G) A) := by
  intro i j u v e
  unfold interpolate
  split
  · rename_i path
    exact Graph.connected A v ⟨u,e⟩ path
  · rfl

/-- Edge measurability as a literal factorization through the observed table. -/
theorem asDecoder {guess : V → V → (V → G) → G} (blind : EdgeBlind A guess)
    (i j : V) :
    ∃ decoder : ({e : V × V // A.Adj e.1 e.2} → G) → G,
      ∀ H, guess i j H = decoder (fun e => H e.val.1 * (H e.val.2)⁻¹) := by
  let table := fun (H : V → G) (e : {e : V × V // A.Adj e.1 e.2}) => H e.val.1 * (H e.val.2)⁻¹
  have fact : Function.FactorsThrough (guess i j) table := by
    intro u v eq
    exact blind i j u v (fun a b e => congrFun eq ⟨(a,b),e⟩)
  obtain ⟨f, h⟩ := (Function.factorsThrough_iff _).mp fact
  exact ⟨f, fun H => congrFun h H⟩

noncomputable def move (i j : V) (u : G) (H : V → G) : V → G :=
  (Graph.shift (A := A) (base := H) i j u ⟨H, fun _ _ _ => rfl⟩).val

theorem moveBack {i j : V} (h : ¬ A.Reachable i j) (u : G) (H : V → G) :
    move A i j u⁻¹ (move A i j u H) = H :=
  congrArg Subtype.val (Graph.undo (base := H) h u ⟨H, fun _ _ _ => rfl⟩)

theorem moveBlind {guess : V → V → (V → G) → G} (blind : EdgeBlind A guess)
    (i j : V) (u : G) (H : V → G) :
    guess i j (move A i j u H) = guess i j H :=
  blind i j _ _ (Graph.shift (A := A) (base := H) i j u ⟨H, fun _ _ _ => rfl⟩).property

variable [Fintype V] [DecidableEq V] [Fintype G]

noncomputable def score (guess : V → V → (V → G) → G) (i j : V) :=
  accuracy (fun _ => 1 / (Fintype.card (V → G) : ℝ))
    (fun H : V → G => H i * (H j)⁻¹) (guess i j)

theorem exactChance {guess : V → V → (V → G) → G} (blind : EdgeBlind A guess)
    {i j : V} (h : ¬ A.Reachable i j) :
    score guess i j = 1 / (Fintype.card G : ℝ) := by
  let weight := 1 / (Fintype.card (V → G) : ℝ)
  let hit := fun (g : G) (H : V → G) =>
    if H i * (H j)⁻¹ = guess i j H * g then weight else 0
  have eq (g : G) : (∑ H, hit g H) = score guess i j := by
    let e : Equiv.Perm (V → G) := ⟨move A i j g, move A i j g⁻¹, moveBack A h g,
      by simpa using (moveBack A h g⁻¹)⟩
    rw [← Equiv.sum_comp e (hit g)]
    apply Finset.sum_congr rfl
    intro H _
    have act : move A i j g H i * (move A i j g H j)⁻¹ = H i * (H j)⁻¹ * g := by
      simp only [move, Graph.shift, if_neg h, SimpleGraph.Reachable.rfl, if_true]
      group
    change (if move A i j g H i * (move A i j g H j)⁻¹ = guess i j (move A i j g H) * g
      then weight else 0) = _
    simp only [act, moveBlind A blind, mul_left_inj]
    rfl
  have single (H : V → G) : ∑ g, hit g H = weight := by
    simp only [hit, ← inv_mul_eq_iff_eq_mul]
    exact Fintype.sum_ite_eq _ (fun _ => weight)
  have n : (0:ℝ) < Fintype.card (V → G) := by exact_mod_cast Fintype.card_pos
  have g : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [eq_div_iff g.ne', mul_comm]
  calc
    _ = ∑ g, ∑ H, hit g H := by simp_rw [eq]; simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [single]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ n.ne'


noncomputable def linked (i j : V) : ℝ := if A.Reachable i j then 1 else 0

theorem edgeOptimal (hn : 1 < (Fintype.card V : ℝ)) :
    let g := (Fintype.card G : ℝ)
    let b := 1 / g + (1-1 / g)*pairMean (linked A)
    pairMean (score (interpolate (G := G) A)) = b ∧
      ∀ guess : V → V → (V → G) → G, EdgeBlind A guess → pairMean (score guess) ≤ b := by
  let b := 1/(Fintype.card G:ℝ)
  have eq : (fun i j => score (interpolate (G := G) A) i j) =
      fun i j => (1-b)*linked A i j + 0*linked A i j + b := by
    funext i j
    by_cases h : A.Reachable i j
    · have n : (0:ℝ) < Fintype.card (V → G) := by exact_mod_cast Fintype.card_pos
      simp only [score, accuracy, interpolate, h, linked, if_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ n.ne']
      ring
    · rw [exactChance A (interpolateBlind A) h]
      simp [linked, h, b]
  have base : pairMean (score (interpolate (G := G) A)) = b + (1-b)*pairMean (linked A) := by
    change pairMean (fun i j => score (interpolate (G := G) A) i j) = _
    rw [eq, pairLinear (linked A) (linked A) _ _ _ hn]
    ring
  refine ⟨base, fun guess blind => ?_⟩
  apply le_trans _ base.le
  apply pairMono hn
  intro i j _
  by_cases h : A.Reachable i j
  · unfold score accuracy
    apply Finset.sum_le_sum
    intro H _
    simp only [interpolate, h, if_true]
    split
    · exact le_rfl
    · positivity
  · rw [exactChance A blind h, exactChance A (interpolateBlind A) h]
end ContinualLearning.Prediction
