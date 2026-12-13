import ContinualLearning.History
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

namespace ContinualLearning

/-- K indexes exactly the distinct future profiles. Fixed-length codes, at one cut. -/
theorem exactBits {H K D X Y : Type} [Fintype K] [Nonempty K]
    (R : H → List D → X → Y) (cls : H → K) (rep : K → H)
    (sectionEq : ∀ i, cls (rep i) = i)
    (profiles : ∀ a b, cls a = cls b ↔ SameFuture R a b) (bits : ℕ) :
    (∃ (enc : H → Fin (2^bits)) (out : Fin (2^bits) → List D → X → Y),
       Exact R enc out) ↔ Nat.clog 2 (Fintype.card K) ≤ bits := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  constructor
  · rintro ⟨enc, out, ok⟩
    have inj : Function.Injective (fun k => enc (rep k)) := by
      intro i j eq
      simpa only [sectionEq] using (profiles _ _).mpr (collision ok
        (show enc (rep i) = enc (rep j) from eq))
    simpa using Fintype.card_le_of_injective _ inj
  · intro bound
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card K ≤ Fintype.card (Fin (2^bits)) by simpa)
    refine ⟨fun h => e (cls h), fun c => R (rep (Function.invFun e c)), ?_⟩
    intro h ds x
    simp only [Function.leftInverse_invFun e.injective (cls h)]
    exact (profiles _ _).mp (sectionEq (cls h)) ds x

/-- Realize the transition on classes without consulting the old history. -/
theorem classStep {K D X Y : Type} (R : List D → X → Y) (c : List D → K)
    (rep : K → List D) (sec : ∀ i, c (rep i) = i)
    (classes : ∀ a b, c a = c b ↔ SameFuture (fun h ds => R (h ++ ds)) a b) :
    ∃ step : K → D → K, ∀ h ds, ds.foldl step (c h) = c (h ++ ds) := by
  refine ⟨fun i d => c (rep i ++ [d]), ?_⟩
  intro h ds
  induction ds generalizing h with
  | nil => simp
  | cons d ds ih =>
    have eq := (classes _ _).mpr (rightCongruence R _ _ ((classes _ _).mp (sec (c h))) d)
    rw [List.foldl_cons, eq, ih]
    simp


theorem fourBitsNecessary (bits : ℕ) (code : ℕ → Fin (2^bits))
    (read : Fin (2^bits) → ℕ → Prop)
    (ok : ∀ i j : ℕ, 1 ≤ i → i ≤ 31 → 2 ≤ j → j ≤ 30 → i ≠ j →
      (read (code i) j ↔ i < j)) : 4 ≤ bits := by
  have inj : Function.Injective (fun a : Fin 16 => code (2*a.val+1)) :=
    fun {a b} => sixteenDistinct code read ok a b
  have bound : 16 ≤ 2^bits := by simpa using Fintype.card_le_of_injective _ inj
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr bound

end ContinualLearning
