import ContinualLearning.RandomGraphBridge

namespace ContinualLearning.ER
open scoped Classical

variable {Ω Ξ V : Type} [Fintype Ω] [Fintype Ξ] {A : Ω → SimpleGraph V}
  {B : Ξ → SimpleGraph V} {μ : Ω → ℝ} {ν : Ξ → ℝ} {a b : ℝ}

/-- Independent first and second edge samples, allowing a pair to appear twice. -/
theorem Law.union (first : Law A μ a) (second : Law B ν b) :
    Law (fun w : Ω × Ξ => A w.1 ⊔ B w.2) (fun w => μ w.1 * ν w.2) (a + b - a*b) := by
  refine ⟨fun w => mul_nonneg (first.nonnegative w.1) (second.nonnegative w.2), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, second.total, mul_one, first.total]
  intro x y xy f fresh
  let g := fun (c : SimpleGraph V) => avg B ν (fun d => f (c ⊔ d))
  have localG (c d : SimpleGraph V) (e : ∀ i j, (i ≠ x ∨ j ≠ y) → (i ≠ y ∨ j ≠ x) →
      (c.Adj i j ↔ d.Adj i j)) : g c = g d := by
    unfold g avg
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (ν t * ·) (fresh _ _ (fun i j l r => by
      simp only [SimpleGraph.sup_adj, e i j l r]))
  have inner (c : SimpleGraph V) :
      avg B ν (fun d => @ite ℝ ((c ⊔ d).Adj x y) (Classical.propDecidable _) (f (c ⊔ d)) 0) =
        b * g c + (1-b) * (if c.Adj x y then g c else 0) := by
    by_cases h : c.Adj x y
    · simp only [SimpleGraph.sup_adj, h, true_or, if_true, g]
      ring
    · simp only [SimpleGraph.sup_adj, h, false_or, if_false, mul_zero, add_zero, g]
      apply second.independent x y xy
      intro d e eq
      apply fresh
      intro i j l r
      simp only [SimpleGraph.sup_adj, eq i j l r]
  have outer := first.independent x y xy g localG
  have dis (F : SimpleGraph V → ℝ) :
      avg (fun w : Ω × Ξ => A w.1 ⊔ B w.2) (fun w => μ w.1 * ν w.2) F =
      avg A μ (fun c => avg B ν (fun d => F (c ⊔ d))) := by
    unfold avg
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, mul_assoc]
  rw [dis, dis]
  refine (congrArg (avg A μ) (funext inner)).trans ?_
  change avg A μ _ = _ * avg A μ g
  rw [show avg A μ (fun c => b * g c + (1 - b) * (if c.Adj x y then g c else 0)) =
      b * avg A μ g + (1 - b) * avg A μ (fun c => if c.Adj x y then g c else 0) by
        unfold avg
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;> ring, outer]
  ring


/-- Toss one Bernoulli coin per unordered pair. Diagonal coins are discarded. -/
def coinGraph (w : Sym2 V → Bool) : SimpleGraph V where
  Adj i j := i ≠ j ∧ w s(i, j)
  symm := by
    intro i j h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨by simp⟩

variable [DecidableEq V] [Fintype V]

noncomputable def coinWeight (p : ℝ) (w : Sym2 V → Bool) : ℝ :=
  ∏ i, if w i then p else 1 - p

theorem coinLaw {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    Law (coinGraph (V := V)) (coinWeight p) p := by
  refine ⟨fun w => Finset.prod_nonneg fun i _ => ?_, ?_, ?_⟩
  · split <;> linarith
  · unfold coinWeight
    rw [← Fintype.prod_sum (κ := fun _ : Sym2 V => Bool)
      (fun _ b => if b then p else 1-p)]
    simp
  intro x y xy f fresh
  unfold avg
  let e := s(x,y)
  let split := (Equiv.funSplitAt e Bool).symm
  rw [← split.sum_comp, ← split.sum_comp (fun w => coinWeight p w * f (coinGraph w)),
     Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro rest _
  let w := fun b => split (b,rest)
  have on (b) : w b e = b := by simp [w, split]
  have off (b) (i : Sym2 V) (hi : i ≠ e) : w b i = rest ⟨i,hi⟩ := by
    simp [w, split, hi]
  have emits (b) : (coinGraph (w b)).Adj x y ↔ b = true :=
    and_iff_right xy |>.trans (by rw [show s(x,y) = e from rfl, on])
  have const : f (coinGraph (w false)) = f (coinGraph (w true)) := by
    apply fresh
    intro i j u v
    have ne : s(i,j) ≠ e := by
      unfold e
      rw [Ne, Sym2.eq_iff]
      tauto
    simp only [coinGraph, off _ _ ne]
  let factor := ∏ i ∈ Finset.univ.erase e, if w true i then p else 1-p
  have weight (b) : coinWeight p (w b) = (if b then p else 1-p) * factor := by
    unfold coinWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), on]
    congr 1
    apply Finset.prod_congr rfl
    intro i mem
    simp only [off _ _ (Finset.mem_erase.mp mem).1]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  change coinWeight p (w true) * (if (coinGraph (w true)).Adj x y then f (coinGraph (w true)) else 0)
    + coinWeight p (w false) * (if (coinGraph (w false)).Adj x y then f (coinGraph (w false)) else 0) =
    p * (coinWeight p (w true) * f (coinGraph (w true)) + coinWeight p (w false) * f (coinGraph (w false)))
  simp only [emits, weight, const, Bool.false_eq_true, if_true, if_false]
  ring

end ContinualLearning.ER
