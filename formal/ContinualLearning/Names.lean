import ContinualLearning.RandomGraphBridge
import ContinualLearning.Colours

namespace ContinualLearning.ER
noncomputable section
open scoped Classical
open Finset
variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {n : ℕ} {p : ℝ}
abbrev Net (n : ℕ) := SimpleGraph (Fin n)
def matchEdges (s : Finset (Fin n × Fin n)) (H A : Net n) : ℝ :=
  ∏ e ∈ s, if A.Adj e.1 e.2 ↔ H.Adj e.1 e.2 then 1 else 0

variable {G : Ω → Net n} {μ : Ω → ℝ} {F : Ω' → Net n} {ν : Ω' → ℝ}

theorem cylinder (law : Law G μ p) (H : Net n) (s : Finset (Fin n × Fin n))
    (ord : ∀ e ∈ s, e.1 < e.2) : avg G μ (matchEdges s H) =
    ∏ e ∈ s, if H.Adj e.1 e.2 then p else 1-p := by
  induction s using Finset.induction_on with
  | empty => simpa [avg,matchEdges] using law.total
  | @insert e s he ih =>
    obtain ⟨x,y⟩ := e
    have xy : x < y := ord (x,y) (mem_insert_self _ _)
    have hs := fun e h => ord e (mem_insert_of_mem h)
    have a := law.independent x y xy.ne (matchEdges s H) (by
      intro A B other
      apply Finset.prod_congr rfl
      rintro ⟨u,v⟩ h
      have uv : u < v := hs (u,v) h
      have h₁ : u ≠ x ∨ v ≠ y := by
        by_contra! c
        exact he (c.1 ▸ c.2 ▸ h)
      simp only [other u v h₁ (by omega)])
    rw [Finset.prod_insert he, ← ih hs]
    by_cases h : H.Adj x y
    · simpa [avg, matchEdges, Finset.prod_insert he, h, ite_mul] using a
    · rw [if_neg h, sub_mul, one_mul, ← a]
      unfold avg
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      by_cases g : (G w).Adj x y <;> simp [matchEdges, Finset.prod_insert he, h, g]

def edgeSet (n : ℕ) := Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)
theorem match_all (H A : Net n) : matchEdges (edgeSet n) H A = if A = H then 1 else 0 := by
  split
  · rename_i h; simp [matchEdges,h]
  · rename_i ne
    have diff : ∃ x y, x < y ∧ ¬(A.Adj x y ↔ H.Adj x y) := by
      by_contra! eq
      apply ne
      apply SimpleGraph.ext
      funext i j
      apply propext
      rcases lt_trichotomy i j with h|h|h
      · exact eq i j h
      · simp [h]
      · exact (A.adj_comm i j).trans ((eq j i h).trans (H.adj_comm j i))
    obtain ⟨x,y,lt,no⟩ := diff
    exact Finset.prod_eq_zero (i := (x,y)) (by simp [edgeSet,lt]) (if_neg no)

theorem lawUnique (a : Law G μ p) (b : Law F ν p) (f : Net n → ℝ) :
    avg G μ f = avg F ν f := by
  have eq (H : Net n) : Info.mass μ G H = Info.mass ν F H := by
    have lt : ∀ e ∈ edgeSet n, e.1 < e.2 := fun _ h => (Finset.mem_filter.mp h).2
    have h := (cylinder a H _ lt).trans (cylinder b H _ lt).symm
    simpa [avg, match_all, mul_ite, Info.mass] using h
  unfold avg
  rw [← Info.sum_mass_mul, ← Info.sum_mass_mul ν]
  simp_rw [eq]

theorem permLaw (a : Law G μ p) (e : Equiv.Perm (Fin n)) :
    Law (fun w => SimpleGraph.comap e (G w)) μ p := by
  refine ⟨a.nonnegative, a.total, ?_⟩
  intro x y ne f fresh
  apply a.independent (e x) (e y) (e.injective.ne ne) (fun g => f (SimpleGraph.comap e g))
  intro g h same
  apply fresh
  intro i j n₁ n₂
  exact same (e i) (e j) (by simpa) (by simpa)

theorem permAverage (a : Law G μ p) (f : Net n → ℝ) :
    avg (fun w : Ω × Equiv.Perm (Fin n) => SimpleGraph.comap w.2 (G w.1))
      (Info.extend μ (Equiv.Perm (Fin n))) f = avg G μ f := by
  unfold avg
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Info.extend, div_eq_mul_inv, mul_right_comm _ (_ : ℝ)⁻¹, ← Finset.sum_mul]
  have h (e : Equiv.Perm (Fin n)) := lawUnique (permLaw a e) a f
  unfold avg at h
  simp_rw [h]
  have pos : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end
end ContinualLearning.ER
