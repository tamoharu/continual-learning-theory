import ContinualLearning.Exchange
import ContinualLearning.Roots
import ContinualLearning.PredictionPairs
import Mathlib.Data.Fin.Tuple.Sort

/-! Reduction to the fixed-graph bound without assuming an ordering, an auxiliary
code of prescribed entropy, or a witness decoder. -/
namespace ContinualLearning.Prediction
open scoped Classical
open Real

theorem sortedClasses {V : Type} [Fintype V] (R : V → V → Prop) (E : Equivalence R) :
    ∃ (r : ℕ) (part : V → Fin r) (root : Fin r → V),
      Function.RightInverse root part ∧ (∀ i j, R i j ↔ part i = part j) ∧
        Antitone (size part) := by
  let q : Setoid V := ⟨R,E⟩
  let r := Fintype.card (Quotient q)
  let e := Fintype.equivFin (Quotient q)
  let c : V → Fin r := fun i => e (Quotient.mk q i)
  let a : Fin r → ℝ := fun i => -size c i
  let t := Tuple.sort a
  let part : V → Fin r := fun i => t.symm (c i)
  let root : Fin r → V := fun l => Quotient.out (e.symm (t l))
  refine ⟨r, part, root, ?_, ?_, ?_⟩
  · intro l
    simp [part,c,root]
  · intro i j
    simp [part,c,Quotient.eq,q]
  · have eq (i : Fin r) : size part i = size c (t i) := by
      unfold size
      apply Finset.sum_congr rfl
      intro j _
      simp [part, Equiv.symm_apply_eq]
    intro i j h
    rw [eq,eq]
    have H : -size c (t i) ≤ -size c (t j) := Tuple.monotone_sort a h
    exact neg_le_neg_iff.mp H

theorem sortedSize {n r : ℕ} (R : Fin n → Fin n → Prop) (part : Fin n → Fin r)
    (eq : ∀ i j, R i j ↔ part i = part j) (i : Fin n) :
    size part (part i) = (Info.size R i : ℝ) := by
  have h (j : Fin n) : part j = part i ↔ R i j := eq_comm.trans (eq i j).symm
  unfold size Info.size
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype]

theorem partitionBound {n k : ℕ} {Ω C G : Type} [Fintype Ω] [Fintype C] [Group G]
    [Fintype G] {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (R : Fin n → Fin n → Prop) (E : Equivalence R) (s : Ω → C) (z : Ω → Fin n → G)
    (guess : Fin n → Fin n → Ω → G)
    (blind : ∀ i j u v, s u = s v →
      (∀ a b, R a b → (z u a)⁻¹ * z u b = (z v a)⁻¹ * z v b) →
      guess i j u = guess i j v) (hn : 1 < n) (hk : 1 ≤ k) :
    let b := 1 / (Fintype.card G : ℝ)
    let D := (n:ℝ) * Real.log (Fintype.card G) - Info.condH p z s
    pairMean (fun i j => accuracy p (fun w => (z w i)⁻¹ * z w j) (guess i j)) ≤
      b + (1-b) * pairMean (fun i j => if k < Info.size R i ∧ k < Info.size R j then 1 else 0)
        + (1-b) * (((k:ℝ)-1)/((n:ℝ)-1)) + √((k:ℝ) * D / ((n:ℝ)-1)) := by
  obtain ⟨r,part,root,hr,eq,sorted⟩ := sortedClasses R E
  have h := fixedBound hp ht part s (off part root z) (baseRoot root z) z
    (fun i j w => (z w i)⁻¹ * z w j) guess (root_decode _ _ _ _) (root_budget _ _ hr)
    (root_witness _ _ _ _ _ (fun i j u v e a =>
      blind i j u v e (fun l t d => a l t ((eq l t).mp d)))) sorted
    (by rw [Fintype.card_fin]; exact_mod_cast hn) (k := (k:ℝ)) (by exact_mod_cast hk)
  have hl : large part k = fun i j => if k < Info.size R i ∧ k < Info.size R j
      then 1 else 0 := by
    funext i j
    simp [large,sortedSize R part eq]
  simpa only [hl, Fintype.card_fin] using h

end ContinualLearning.Prediction
