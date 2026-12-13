import ContinualLearning.PredictionEntropy
import Mathlib.Tactic.Group

/-! Finite partition coordinates for a fixed later graph. -/
namespace ContinualLearning.Prediction
open ContinualLearning.Info
open scoped Classical

variable {V Ω C G : Type} [Group G] {r : ℕ}

abbrev OffCode (part : V → Fin r) (root : Fin r → V) (G : Type) :=
  {i : V // root (part i) ≠ i} → G

def baseRoot (root : Fin r → V) (z : Ω → V → G) (w : Ω) (l : Fin r) : G :=
  z w (root l)

def off (part : V → Fin r) (root : Fin r → V) (z : Ω → V → G)
    (w : Ω) : OffCode part root G :=
  fun i => (z w (root (part i.val)))⁻¹ * z w i.val

noncomputable def rel (part : V → Fin r) (root : Fin r → V)
    (l : OffCode part root G) (i : V) : G :=
  if h : root (part i) ≠ i then l ⟨i,h⟩ else 1

theorem recover_rel (part : V → Fin r) (root : Fin r → V) (z : Ω → V → G)
    (w : Ω) (i : V) :
    rel part root (off part root z w) i = (z w (root (part i)))⁻¹ * z w i := by
  unfold rel
  split
  · rfl
  · rename_i h
    simp [not_ne_iff.mp h]

theorem recover_vertex (part : V → Fin r) (root : Fin r → V) (z : Ω → V → G)
    (w : Ω) (i : V) :
    baseRoot root z w (part i) * rel part root (off part root z w) i = z w i := by
  rw [recover_rel]
  simp [baseRoot]

theorem root_decode (part : V → Fin r) (root : Fin r → V) (s : Ω → C) (z : Ω → V → G)
    (u v : Ω) (_hs : s u = s v) (ho : off part root z u = off part root z v)
    (hr : baseRoot root z u = baseRoot root z v) : z u = z v := by
  funext i
  rw [← recover_vertex part root z u i, ho, hr, recover_vertex]

omit [Group G] in
theorem root_budget [Fintype V] [DecidableEq V] [Fintype G] (part : V → Fin r)
    (root : Fin r → V) (hr : Function.RightInverse root part) :
    Real.log (Fintype.card (OffCode part root G)) ≤
      (Fintype.card V : ℝ) * Real.log (Fintype.card G) - r * Real.log (Fintype.card G) := by
  let e : Fin r ≃ {i : V // root (part i) = i} :=
    ⟨fun a => ⟨root a, by rw [hr a]⟩, fun i => part i, hr, fun i => Subtype.ext i.property⟩
  have hd : Fintype.card {i : V // root (part i) ≠ i} = Fintype.card V - r := by
    rw [Fintype.card_subtype_compl (fun i => root (part i) = i),
      ← Fintype.card_congr e, Fintype.card_fin]
  have hle : r ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective _ hr.injective
  rw [Fintype.card_fun, hd, Nat.cast_pow, Real.log_pow, Nat.cast_sub hle, sub_mul]

theorem same_label (part : V → Fin r) (root : Fin r → V) (z : Ω → V → G)
    (u v : Ω) (ho : off part root z u = off part root z v) (i j : V)
    (e : part i = part j) :
    (z u i)⁻¹ * z u j = (z v i)⁻¹ * z v j := by
  have h (w : Ω) : (z w i)⁻¹ * z w j =
      (rel part root (off part root z w) i)⁻¹ * rel part root (off part root z w) j := by
    rw [recover_rel, recover_rel, e]
    group
  rw [h u, ho, ← h v]

/-- Even an arbitrary decoder sees only old state and relative differences
within each new component. Hitting the requested transform identifies the later root. -/
theorem root_witness (part : V → Fin r) (root : Fin r → V)
    (s : Ω → C) (z : Ω → V → G) (guess : V → V → Ω → G)
    (blind : ∀ i j u v, s u = s v →
      (∀ a b, part a = part b → (z u a)⁻¹ * z u b = (z v a)⁻¹ * z v b) →
      guess i j u = guess i j v)
    (i j : V) (ne : part i ≠ part j) :
    ∃ f : (OffCode part root G × C) × (Fin r → G) → G, ∀ w,
      (z w i)⁻¹ * z w j = guess i j w →
      baseRoot root z w (max (part i) (part j)) =
      f (view (pair (off part root z) s) (baseRoot root z) (max (part i) (part j)).val w) := by
  have fact : Function.FactorsThrough (guess i j) (pair (off part root z) s) := by
    intro u v e
    exact blind i j u v (congrArg Prod.snd e)
      (same_label part root z u v (congrArg Prod.fst e))
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp fact
  have h1 (w : Ω) (a b : V) :
      baseRoot root z w (part b) =
        baseRoot root z w (part a) * rel part root (off part root z w) a *
          ((z w a)⁻¹ * z w b) * (rel part root (off part root z w) b)⁻¹ := by
    rw [recover_vertex, recover_rel]
    unfold baseRoot
    group
  rcases lt_or_gt_of_ne ne with h|h
  · rw [max_eq_right h.le]
    refine ⟨fun v => v.2 (part i) * rel part root v.1.1 i * g v.1 * (rel part root v.1.1 j)⁻¹, ?_⟩
    intro w hw
    rw [h1 w i j, hw, hg]
    simp [view, h, pair]
  · rw [max_eq_left h.le]
    refine ⟨fun v => v.2 (part j) * rel part root v.1.1 j * (g v.1)⁻¹ *
      (rel part root v.1.1 i)⁻¹, ?_⟩
    intro w hw
    have hi : (z w j)⁻¹ * z w i = (guess i j w)⁻¹ := by rw [← hw]; group
    rw [h1 w j i, hi, hg]
    simp [view, h, pair]

end ContinualLearning.Prediction
