import ContinualLearning.RandomGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ContinualLearning.ER
open scoped Classical
open Finset
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype Ω]

def avg (G : Ω → SimpleGraph V) (μ : Ω → ℝ) (f : SimpleGraph V → ℝ) : ℝ :=
  ∑ ω, μ ω * f (G ω)

/-- A finite independent-edge law via its defining single-edge independence:
changing the edge {x,y} cannot affect a test of the remaining edges. -/
structure Law (G : Ω → SimpleGraph V) (μ : Ω → ℝ) (p : ℝ) : Prop where
  nonnegative : ∀ w, 0 ≤ μ w
  total : ∑ w, μ w = 1
  independent : ∀ x y : V, x ≠ y → ∀ f : SimpleGraph V → ℝ,
    (∀ g h : SimpleGraph V, (∀ i j, (i ≠ x ∨ j ≠ y) → (i ≠ y ∨ j ≠ x) →
      (g.Adj i j ↔ h.Adj i j)) → f g = f h) →
    avg G μ (fun g => if g.Adj x y then f g else 0) = p * avg G μ f

variable {G : Ω → SimpleGraph V} {μ : Ω → ℝ} {p : ℝ}
def LocalOn (D : Finset V) (f : SimpleGraph V → ℝ) : Prop :=
  ∀ g h : SimpleGraph V, (∀ i ∈ D, ∀ j ∈ D, g.Adj i j ↔ h.Adj i j) → f g = f h

omit [DecidableEq V] in
lemma splitEdge (law : Law G μ p) (x y : V) (xy : x ≠ y)
    (f₀ f₁ : SimpleGraph V → ℝ)
    (fresh : ∀ b ∈ ({f₀, f₁} : Finset (SimpleGraph V → ℝ)),
      ∀ g h : SimpleGraph V, (∀ i j, (i ≠ x ∨ j ≠ y) → (i ≠ y ∨ j ≠ x) →
      (g.Adj i j ↔ h.Adj i j)) → b g = b h) :
    avg G μ (fun g => if g.Adj x y then f₁ g else f₀ g) =
      (1-p) * avg G μ f₀ + p * avg G μ f₁ := by
  have h₀ := law.independent x y xy f₀ (fresh _ (by simp))
  have h₁ := law.independent x y xy f₁ (fresh _ (by simp))
  rw [sub_mul, one_mul, ← h₀, ← h₁]
  unfold avg
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  by_cases h : (G ω).Adj x y <;> simp [h]

lemma row (law : Law G μ p) (x : V) (U : Finset V) (hx : x ∉ U)
    (F : Finset V → SimpleGraph V → ℝ) (r : ℕ → ℝ)
    (loc : ∀ B ⊆ U, ∀ g h : SimpleGraph V, (∀ i j, i ≠ x → j ≠ x →
        (g.Adj i j ↔ h.Adj i j)) → F B g = F B h)
    (val : ∀ B ⊆ U, avg G μ (F B) = r B.card) :
    avg G μ (fun g => F (U.filter (g.Adj x)) g) = draw p U.card r := by
  induction U using Finset.induction_on generalizing F r with
  | empty => simpa [draw] using val ∅ (by simp)
  | @insert y U hy ih =>
    have hxU : x ∉ U := fun h => hx (mem_insert_of_mem h)
    have ne : x ≠ y := by rintro rfl; simp at hx
    let f : Finset V → SimpleGraph V → ℝ := fun B g =>
      F (B ∪ (U.filter (g.Adj x))) g
    have step (B : Finset V) (hB : B ⊆ {y}) (g h : SimpleGraph V)
        (e : ∀ i j, (i ≠ x ∨ j ≠ y) → (i ≠ y ∨ j ≠ x) → (g.Adj i j ↔ h.Adj i j)) :
        f B g = f B h := by
      have same : U.filter (g.Adj x) = U.filter (h.Adj x) := by
        apply filter_congr
        intro z hz
        exact e x z (Or.inr (by rintro rfl; exact hy hz)) (.inl ne)
      unfold f
      rw [same]
      apply loc
      · exact union_subset (hB.trans (by simp)) ((filter_subset _ _).trans (subset_insert _ _))
      · exact fun i j ni nj => e i j (.inl ni) (.inr nj)
    have eq (g : SimpleGraph V) :
        F ((insert y U).filter (g.Adj x)) g =
        if g.Adj x y then f {y} g else f ∅ g := by
      rw [filter_insert]; split <;> simp [f]
    simp_rw [eq]
    rw [splitEdge law x y ne (f ∅) (f {y}) (by
      intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact step ∅ (by simp)
      · exact step {y} (by simp)), card_insert_of_notMem hy, draw]
    have left := ih hxU F r (fun B s => loc _ (s.trans (subset_insert _ _)))
      (fun B s => val _ (s.trans (subset_insert _ _)))
    have right := ih hxU (fun B => F (insert y B)) (fun j => r (j+1))
      (fun B s => loc _ (insert_subset_insert y s)) (by
        intro B s
        rw [val _ (insert_subset_insert y s), card_insert_of_notMem (by exact fun h => hy (s h))])
    rw [← left, ← right]
    simp [f]

/-- Reachability restricted to D with seeds A. -/
inductive Visit (g : SimpleGraph V) (D A : Finset V) : V → Prop
  | seed {i} (hi : i ∈ A) : Visit g D A i
  | step {i j} (hi : Visit g D A i) (e : g.Adj i j) (hj : j ∈ D) : Visit g D A j

def cluster (g : SimpleGraph V) (D A : Finset V) := D.filter (Visit g D A)

variable {D A : Finset V} {g h : SimpleGraph V}
omit [DecidableEq V] in
lemma Visit.mem {i : V} (hv : Visit g D A i) (s : A ⊆ D) : i ∈ D := by
  cases hv with
  | seed a => exact s a
  | step _ _ b => exact b

omit [DecidableEq V] in
lemma Visit.transport {i : V} (hv : Visit g D A i) (s : A ⊆ D)
    (e : ∀ i ∈ D, ∀ j ∈ D, g.Adj i j ↔ h.Adj i j) : Visit h D A i := by
  induction hv with
  | seed a => exact .seed a
  | step vi edge b ih => exact .step ih ((e _ (vi.mem s) _ b).mp edge) b

omit [DecidableEq V] in
lemma clusterLocal (s : A ⊆ D)
    (e : ∀ i ∈ D, ∀ j ∈ D, g.Adj i j ↔ h.Adj i j) :
    cluster g D A = cluster h D A :=
  filter_congr fun _ _ => ⟨fun v => v.transport s e,
    fun v => v.transport s (fun i hi j hj => (e i hi j hj).symm)⟩

lemma clusterStep (s : A ⊆ D) {x : V} (hx : x ∈ A) :
    cluster g D A =
      insert x (cluster g (D.erase x) (A.erase x ∪ (D \ A).filter (g.Adj x))) := by
  let B := A.erase x ∪ (D \ A).filter (g.Adj x)
  have fw {i : V} (v : Visit g D A i) : i = x ∨ Visit g (D.erase x) B i := by
    induction v with
    | @seed i a =>
      by_cases eq : i = x
      · exact Or.inl eq
      · exact Or.inr (.seed (mem_union_left _ (mem_erase.mpr ⟨eq,a⟩)))
    | @step i j _ e b ih =>
      by_cases eq : j = x
      · exact Or.inl eq
      right
      rcases ih with rfl | vi
      · apply Visit.seed
        by_cases a : j ∈ A
        · exact mem_union_left _ (mem_erase.mpr ⟨eq,a⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨b,a⟩,e⟩)
      · exact .step vi e (mem_erase.mpr ⟨eq,b⟩)
  have bw {i : V} (v : Visit g (D.erase x) B i) : Visit g D A i := by
    induction v with
    | seed a =>
      rcases mem_union.mp a with old | new
      · exact .seed (mem_erase.mp old).2
      · exact .step (.seed hx) (mem_filter.mp new).2
          (mem_sdiff.mp (mem_filter.mp new).1).1
    | step _ e b ih => exact .step ih e (mem_erase.mp b).2
  ext i
  simp only [cluster, mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨a,v⟩
    by_cases eq : i = x
    · exact .inl eq
    · exact .inr ⟨⟨eq,a⟩,(fw v).resolve_left eq⟩
  · rintro (rfl | ⟨⟨_,hD⟩,v⟩)
    · exact ⟨s hx, .seed hx⟩
    · exact ⟨hD,bw v⟩


omit [DecidableEq V] in
lemma clusterEmpty (g : SimpleGraph V) (D : Finset V) :
    cluster g D ∅ = ∅ := by
  have gone (i : V) (v : Visit g D ∅ i) : False := by
    induction v with
    | seed a => simp at a
    | step _ _ _ ih => exact ih
  ext i
  simp [cluster, show ¬ Visit g D ∅ i from gone i]

def reward (f : Finset V → SimpleGraph V → ℝ) (K : ℕ)
    (D A : Finset V) (g : SimpleGraph V) : ℝ :=
  if (cluster g D A).card ≤ K then f (D \ cluster g D A) g else 0

lemma rewardLocal {f : Finset V → SimpleGraph V → ℝ}
    (loc : ∀ B, LocalOn B (f B)) (k : ℕ) (s : A ⊆ D) :
    LocalOn D (reward f k D A) := by
  intro g h e
  unfold reward
  rw [clusterLocal s e]
  split
  · apply loc
    intro i hi j hj
    exact e i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  · rfl

lemma exploreGraph (law : Law G μ p) (f : Finset V → SimpleGraph V → ℝ)
    (r : ℕ → ℝ) (loc : ∀ B, LocalOn B (f B))
    (val : ∀ B, avg G μ (f B) = r B.card)
    (k : ℕ) (s : A ⊆ D) :
    avg G μ (reward f k D A) = explore p r k A.card (D \ A).card := by
  induction k generalizing A D with
  | zero =>
    by_cases e : A = ∅
    · subst A
      simp [avg, reward, clusterEmpty, explore, ← val]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    have h (g : SimpleGraph V) : (cluster g D A).Nonempty :=
      ⟨x,mem_filter.mpr ⟨s hx, Visit.seed hx⟩⟩
    have nz (g : SimpleGraph V) := (card_pos.mpr (h g)).not_ge
    rw [← card_erase_add_one hx]
    simp [avg, reward, nz, explore]
  | succ k ih =>
    by_cases e : A = ∅
    · subst A
      simp [avg, reward, clusterEmpty, explore, ← val]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    let U := D \ A
    let D' := D.erase x
    let A' := A.erase x
    let F (B : Finset V) := reward f k D' (A' ∪ B)
    have eq (g : SimpleGraph V) : reward f (k+1) D A g = F (U.filter (g.Adj x)) g := by
      let S := cluster g D' (A' ∪ U.filter (g.Adj x))
      have nx : x ∉ S := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have cs : cluster g D A = insert x S := clusterStep s hx
      unfold F reward
      simp only [cs, card_insert_of_notMem nx, Nat.succ_le_succ_iff, sdiff_insert, ← erase_sdiff_comm]
      rfl
    have sub (B : Finset V) (subB : B ⊆ U) : A' ∪ B ⊆ D' := by
      apply union_subset (erase_subset_erase _ s)
      intro v hv
      obtain ⟨dv,av⟩ := mem_sdiff.mp (subB hv)
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, dv⟩
    rw [show reward f (k+1) D A = fun g => F (U.filter (g.Adj x)) g from funext eq,
      ← card_erase_add_one hx, explore]
    apply row law x U (by simp [U,hx])
    · intro B hB g h e
      exact rewardLocal loc k (sub B hB) g h
        fun i hi j hj => e _ _ (mem_erase.mp hi).1 (mem_erase.mp hj).1
    · intro B hB
      unfold F
      rw [ih (sub B hB)]
      have disj : Disjoint A' B := by
        apply disjoint_left.mpr
        intro i hi hj
        exact (mem_sdiff.mp (hB hj)).2 (mem_erase.mp hi).2
      have diff : D' \ (A' ∪ B) = U \ B := by
        ext i
        by_cases ex : i = x
        · simp [ex,D',A',U,hx]
        · simp [ex,D',A',U, and_assoc]
      rw [card_union_of_disjoint disj, diff, card_sdiff_of_subset hB]

omit [DecidableEq V] in
lemma visitOfWalk {x y : V} (w : g.Walk x y) [Fintype V] :
    Visit g univ {y} x := by
  induction w with
  | nil => exact .seed (by simp)
  | cons e _ ih => exact .step ih e.symm (mem_univ _)

omit [DecidableEq V] in
lemma cluster_univ [Fintype V] (x : V) :
    cluster g univ {x} = univ.filter (g.Reachable x) := by
  ext i
  simp only [cluster, mem_filter, mem_univ, true_and]
  constructor
  · intro v
    induction v with
    | seed a => rw [mem_singleton.mp a]
    | step _ e _ ih => exact ih.trans e.reachable
  · rintro ⟨w⟩
    exact visitOfWalk w.reverse

def isSmall (K : ℕ) (D : Finset V) (i : V) (g : SimpleGraph V) : ℝ :=
  if (cluster g D {i}).card ≤ K then 1 else 0

lemma smallOn (law : Law G μ p) (K : ℕ) {i : V} (hi : i ∈ D) :
    avg G μ (isSmall K D i) = small p K 1 (D.card - 1) := by
  have h := exploreGraph law (fun _ _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
    (fun _ => by simp [avg,law.total]) K (singleton_subset_iff.mpr hi)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi), card_singleton] at h
  exact h

end
end ContinualLearning.ER
