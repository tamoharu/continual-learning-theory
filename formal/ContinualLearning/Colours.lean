import ContinualLearning.Exchange
import ContinualLearning.Replicas
import Mathlib.Algebra.Group.Pi.Basic

namespace ContinualLearning.Info
noncomputable section
open Real Equiv
open scoped Classical
variable {Ω A G S : Type} {n m : ℕ}
def extend (p : Ω → ℝ) (A : Type) [Fintype A] (w : Ω × A) : ℝ :=
  p w.1 / (Fintype.card A : ℝ)

variable [Fintype A] {p : Ω → ℝ}
theorem ext_nn (hp : ∀ u, 0 ≤ p u) (w : Ω × A) :
    0 ≤ extend p A w := div_nonneg (hp _) (by positivity)

theorem ext_one [Nonempty A] (u : Ω) : (∑ c : A, extend p A (u,c)) = p u := by
  have h : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [extend, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable [Fintype Ω]
theorem ext_sum [Nonempty A] (h : ∑ u, p u = 1) : ∑ w, extend p A w = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [ext_one]
  exact h

/-- The base includes the random vertex names. Component IDs themselves need not be canonical. -/
def Symmetric (p : Ω → ℝ) (idx : Ω → Fin n → Fin n) :=
  ∀ e : Perm (Fin n), ∃ r : Perm Ω, ∀ u, p (r u) = p u ∧ idx (r u) = idx u ∘ e

variable {idx : Ω → Fin n → Fin n}

omit [Fintype Ω] in
theorem symmetrize (p : Ω → ℝ) (idx : Ω → Fin n → Fin n) :
    Symmetric (extend p (Perm (Fin n))) (fun u => idx u.1 ∘ u.2) := by
  intro e
  refine ⟨prodCongr (Equiv.refl Ω) (Equiv.mulRight e), ?_⟩
  intro u
  exact ⟨rfl,rfl⟩

def rows (idx : Ω → Fin n → Fin n) (w : Ω × (Fin n → A)) := w.2 ∘ idx w.1
def rel (idx : Ω → Fin n → Fin n) (w : Ω) (i j : Fin n) := idx w i = idx w j

theorem rows_ex (h : Symmetric p idx) :
    Exchangeable (extend p (Fin n → A)) (rows idx) := by
  intro z e
  obtain ⟨r, hr⟩ := h e
  symm
  apply Fintype.sum_equiv (prodCongr r (Equiv.refl (Fin n → A)))
  rintro ⟨u,c⟩
  have iff : rows idx (r u,c) = z ∘ e ↔ rows idx (u,c) = z := by
    change c ∘ idx (r u) = _ ↔ _
    rw [(hr u).2, ← Function.comp_assoc]
    exact ⟨fun eq => funext (fun i => by
      simpa [rows] using congrFun eq (e.symm i)), fun eq =>
        congrArg (fun f => f ∘ e) eq⟩
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, iff, extend, (hr u).1]

theorem ext_overflow [Nonempty A] (p : Ω → ℝ) (R : Ω → Fin n → Fin n → Prop) (L : ℕ) :
    overflow (extend p A) (fun u => R u.1) L = overflow p R L := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : L < size (R u) i <;> simp [h, ext_one]

/-- Translate one coordinate. For unequal indices exactly one translate makes the rows agree. -/
theorem sameColour [Group A] (x y : Fin n) (ne : x ≠ y) :
    (Fintype.card A : ℝ) * (∑ c : Fin n → A, if c x = c y then 1 else 0 : ℝ)
    = Fintype.card (Fin n → A) := by
  let act (a : A) := Equiv.mulLeft (fun i : Fin n => if i = x then a else 1)
  let hit (c : Fin n → A) := if c x = c y then (1:ℝ) else 0
  have one (c : Fin n → A) : (∑ a, hit (act a c)) = 1 := by
    have eq (a : A) : hit (act a c) = if a = c y * (c x)⁻¹ then 1 else 0 := by
      change (if (if x = x then a else 1) * c x = (if y = x then a else 1) * c y
        then (1:ℝ) else 0) = _
      have iff : a * c x = c y ↔ a = c y * (c x)⁻¹ := by
        constructor
        · intro h; rw [← h, mul_inv_cancel_right]
        · intro h; rw [h, inv_mul_cancel_right]
      simp [Ne.symm ne, iff]
    simp [eq]
  calc
    _ = ∑ a : A, ∑ c, hit (act a c) := by
      simp_rw [Equiv.sum_comp (act _) hit]
      simp [hit]
    _ = _ := by rw [Finset.sum_comm]; simp [one]

theorem rows_rare [Group A] (hn : 0 < n) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (idx : Ω → Fin n → Fin n) (hk : n ≤ Fintype.card A) (i j : Fin n) :
    (∑ w, extend p (Fin n → A) w * accidental (rel idx w.1) (rows idx w) i j) ≤ 1 / n := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u, p u / n := by
      apply Finset.sum_le_sum
      intro u _
      have pu := hp u
      by_cases ne : idx u j = idx u i
      · simp [accidental, rel, ne, div_nonneg pu (Nat.cast_nonneg n)]
      have nk : (n:ℝ) ≤ Fintype.card A := by exact_mod_cast hk
      have pos : 0 < (n:ℝ) := by exact_mod_cast hn
      have kpos := pos.trans_le nk
      have cp : (0:ℝ) < Fintype.card (Fin n → A) := by exact_mod_cast Fintype.card_pos
      have eq := sameColour (A := A) _ _ ne
      simp only [extend, accidental, rel, rows, Function.comp_apply, Ne.symm ne, not_false_eq_true,
        true_and, ← Finset.mul_sum]
      refine le_trans (b := p u / Fintype.card A) ?_ (div_le_div_of_nonneg_left pu pos nk)
      apply le_of_eq
      field_simp
      rw [← eq]
      ring
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, ht]

variable [Fintype G] [Group G] [Fintype S]
abbrev Samples (Ω G : Type) (n m : ℕ) := Ω × (Fin n → Fin m → G)
def col (idx : Ω → Fin n → Fin n) (i : Fin m) (w : Samples Ω G n m) (j : Fin n) :=
  w.2 (idx w.1 j) i
def side (s : Ω → S) (w : Samples Ω G n m) := s w.1

omit [Group G] [Fintype S] in
theorem identical (idx : Ω → Fin n → Fin n) (s : Ω → S) (i j : Fin m)
    (x : (Fin n → G) × (Unit × S)) :
    mass (extend p (Fin n → Fin m → G)) (pair (col idx i) (pair (fun _ => ()) (side s))) x =
    mass (extend p (Fin n → Fin m → G)) (pair (col idx j) (pair (fun _ => ()) (side s))) x := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin n))
    (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl G))
  apply Fintype.sum_equiv (prodCongr (Equiv.refl Ω) e)
  rintro ⟨u,c⟩
  have eq : col idx j (u,e c) = col idx i (u,c) := by
    ext t
    simp [e, col]
  simp only [prodCongr_apply, Prod.map_apply, Equiv.refl_apply, pair, eq, side, extend]

theorem columnLoss (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (idx : Ω → Fin n → Fin n) (s : Ω → S) (c : Fin m) (q : ℕ)
    (budget : Fintype.card S ≤ 2^q) :
    let μ := extend p (Fin n → Fin m → G)
    let g : ℝ := Fintype.card G
    (m:ℝ) * (n * log g - condH μ (col idx c) (side s)) ≤
      (m:ℝ) * (n * log g) - H μ (rows idx) + q * log 2 := by
  intro μ g
  let W : Samples Ω G n m → Fin n → Fin m → G := rows idx
  let P : Samples Ω G n m → Unit := fun _ => ()
  have pn : ∀ w, 0 ≤ μ w := ext_nn hp
  have sum : ∑ w, μ w = 1 := ext_sum ht
  have ind : ∀ x y, mass μ (pair W P) (x,y) = mass μ W x * mass μ P y := by
    intro x y
    have h : mass μ P y = 1 := by simpa [mass, P] using sum
    rw [h, mul_one]
    unfold mass
    apply Finset.sum_congr rfl
    intro w _
    by_cases eq : W w = x <;> simp [pair, eq]
  have a := amplifier pn sum W P (side s) (col idx c) ind
    (fun i => identical idx s i c) q budget (n * log g)
  have eq : condH μ (col idx c) (pair P (side s)) = condH μ (col idx c) (side s) := by
    unfold condH
    congr 1 <;> apply H_equiv pn <;> intro u v <;> simp [pair]
  rw [eq] at a
  exact a

theorem drawBound (hn : 0 < n) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (sym : Symmetric p idx) (s : Ω → S) (c : Fin m) (q : ℕ)
    (budget : Fintype.card S ≤ 2^q) (hk : n ≤ Fintype.card G ^ m) (L : ℕ) :
    let μ := extend p (Fin n → Fin m → G)
    let g : ℝ := Fintype.card G
    (m:ℝ) * (n * log g - condH μ (col idx c) (side s)) ≤
      n * ((m:ℝ)*log g - log n + L + 2) + overflow p (rel idx) L * log n +
      q * log 2 := by
  intro μ g
  let W : Samples Ω G n m → Fin n → Fin m → G := rows idx
  have pn : ∀ w, 0 ≤ μ w := ext_nn hp
  have sum : ∑ w, μ w = 1 := ext_sum ht
  have a := columnLoss (G := G) hp ht idx s c q budget
  have b := deficit hn pn sum (show Exchangeable μ W from rows_ex sym)
    (fun w => rel idx w.1) (rows_rare hn hp ht idx (by simpa [Fintype.card_fun])) L
  rw [ext_overflow] at b
  linarith

end
end ContinualLearning.Info
