import Std

/-! Deterministic histories. A test is a common future followed by a question. -/
namespace ContinualLearning

variable {H D X Y S : Type}
def SameFuture (R : H → List D → X → Y) (a b : H) : Prop :=
  ∀ ds x, R a ds x = R b ds x

def Exact (R : H → List D → X → Y) (encode : H → S)
    (answer : S → List D → X → Y) : Prop :=
  ∀ h ds x, answer (encode h) ds x = R h ds x

theorem collision {R : H → List D → X → Y} {enc : H → S}
    {out : S → List D → X → Y} (ok : Exact R enc out)
    {a b : H} (eq : enc a = enc b) : SameFuture R a b := by
  intro ds x
  rw [← ok a, ← ok b, eq]

-- The state is the entire response profile, modulo extensional equality.
def advance (p : List D → X → Y) (d : D) : List D → X → Y :=
  fun ds => p (d :: ds)

theorem sequential (p : List D → X → Y) (ds : List D) :
    ds.foldl advance p = fun rest => p (ds ++ rest) := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih => exact ih (advance p d)

theorem rightCongruence (R : List D → X → Y) (a b : List D)
    (eq : SameFuture (fun h ds => R (h ++ ds)) a b) (d : D) :
    SameFuture (fun h ds => R (h ++ ds)) (a ++ [d]) (b ++ [d]) := by
  intro ds x
  simpa using eq (d :: ds) x

-- With a common visible state, at most one of the two distinct targets is hit.
theorem pairBound [DecidableEq Y] (f : S → Y) {s t : S} (e : s = t)
    {a b : Y} (ne : a ≠ b) :
    (if f s = a then 1 else 0 : Nat) + (if f t = b then 1 else 0) ≤ 1 := by
  subst t
  by_cases h : f s = a
  · simp [h, ne]
  · simp [h]; split <;> decide

-- Includes an outer rounding after each addition, even if addition is not associative.
theorem orderCollision (zero : S) (add : S → S → S) (q : S → S)
    (leftId : ∀ x, add zero x = x) (comm : ∀ x y, add x y = add y x)
    (idem : ∀ x, q (q x) = q x) (g : D → S) (a b : D) (suffix : S → S) :
    let step := fun s d => q (add s (q (g d)))
    suffix (step (step zero a) b) = suffix (step (step zero b) a) := by
  simp only [leftId, idem]
  rw [comm]

-- No ties, old strength i ∈ [1,31], threshold j ∈ [2,30].
def bucket (i : Nat) := (i - 1) / 2
theorem fourBitsSuffice (i j : Nat) (hi : 1 ≤ i) (hi' : i ≤ 31) (hne : i ≠ j) :
    bucket i < 16 ∧ (i < j ↔ 2 * bucket i + 1 < j) := by
  unfold bucket
  omega

theorem sixteenDistinct (code : Nat → S) (read : S → Nat → Prop)
    (ok : ∀ i j : Nat, 1 ≤ i → i ≤ 31 → 2 ≤ j → j ≤ 30 → i ≠ j →
      (read (code i) j ↔ i < j)) :
    ∀ a b : Fin 16, code (2*a.val+1) = code (2*b.val+1) → a = b := by
  intro a b eq
  have h (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 30)
      (na : 2*a.val+1 ≠ j) (nb : 2*b.val+1 ≠ j) :
      2*a.val+1 < j ↔ 2*b.val+1 < j := by
    rw [← ok _ _ (by omega) (by omega) lo hi na, eq,
      ok _ _ (by omega) (by omega) lo hi nb]
  by_cases ab : a.val < b.val
  · have := h (2*a.val+2) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases ba : b.val < a.val
  · have := h (2*b.val+2) (by omega) (by omega) (by omega) (by omega)
    omega
  omega

end ContinualLearning
