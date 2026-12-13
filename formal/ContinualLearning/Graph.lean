import Mathlib.FieldTheory.Finiteness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Group
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace ContinualLearning.Graph
variable {V G : Type} [Group G] (A : SimpleGraph V) (base : V → G)

/-- Assignments producing exactly the same edge observations. -/
def World := {f : V → G // ∀ u v, A.Adj u v → f u * (f v)⁻¹ = base u * (base v)⁻¹}

theorem connected (f : World A base) {i j : V} (h : A.Reachable i j) :
    f.val i * (f.val j)⁻¹ = base i * (base j)⁻¹ := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => simp
  | @cons u v w e _ ih =>
    calc
      _ = (f.val u * (f.val v)⁻¹) * (f.val v * (f.val w)⁻¹) := by group
      _ = _ := by rw [f.property u v e, ih]; group

variable {A base} {i j : V}
open Classical in
noncomputable def shift (i j : V) (g : G) (f : World A base) : World A base :=
  ⟨fun v => if A.Reachable i v then f.val v * ((f.val j)⁻¹ * g * f.val j) else f.val v, by
    intro u v e
    have eq : A.Reachable i u ↔ A.Reachable i v :=
      ⟨fun a => a.trans e.reachable, fun a => a.trans e.symm.reachable⟩
    simp only [eq, ← f.property u v e]
    split
    · group
    · rfl⟩

theorem undo (h : ¬ A.Reachable i j) (g : G) (f : World A base) :
    shift i j g⁻¹ (shift i j g f) = f := by
  apply Subtype.ext
  funext v
  simp only [shift, if_neg h]
  split
  · group
  · rfl

/-- Equal fiber sizes under a uniform prior; the action also works for nonabelian groups. -/
theorem disconnected [Fintype G] [DecidableEq G] [Fintype (World A base)]
    (h : ¬ A.Reachable i j) (y : G) :
    Fintype.card G * (∑ f : World A base, if f.val i * (f.val j)⁻¹ = y then 1 else 0 : ℕ) =
    Fintype.card (World A base) := by
  have equal (z : G) :
      (∑ f : World A base, if f.val i * (f.val j)⁻¹ = y then 1 else 0 : ℕ) =
      ∑ f : World A base, if f.val i * (f.val j)⁻¹ = z then 1 else 0 := by
    let g := y⁻¹ * z
    let e : Equiv.Perm (World A base) :=
      ⟨shift i j g, shift i j g⁻¹, undo h g, by simpa using (undo (base := base) h g⁻¹)⟩
    rw [← Equiv.sum_comp e (fun f : World A base =>
      if f.val i * (f.val j)⁻¹ = z then 1 else 0 : World A base → ℕ)]
    apply Finset.sum_congr rfl
    intro f _
    have act : (e f).val i * ((e f).val j)⁻¹ = f.val i * (f.val j)⁻¹ * g := by
      change (shift i j g f).val i * ((shift i j g f).val j)⁻¹ = _
      simp only [shift, if_neg h, SimpleGraph.Reachable.rfl, if_true]
      group
    have yz : y * g = z := by simp [g]
    simp only [act, ← yz, mul_left_inj]
  calc
    _ = ∑ z : G, ∑ f : World A base, if f.val i * (f.val j)⁻¹ = z then 1 else 0 := by
      simp_rw [← equal]
      simp
    _ = _ := by rw [Finset.sum_comm]; simp

end ContinualLearning.Graph
