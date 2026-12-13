import ContinualLearning.Entropy
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-! An elementary orbit bound. We only need the order of the information deficit;
using the larger product of fiber sizes avoids the multinomial mode argument. -/
namespace ContinualLearning.Info
noncomputable section
open scoped Classical
open Real
variable {Ω A : Type} {n : ℕ}

theorem factorial_lower (n : ℕ) :
    (n:ℝ) * log n - n ≤ log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne')]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n; norm_num
    have pos : 0 < (n:ℝ) := by exact_mod_cast h
    have q := log_le_sub_one_of_pos (show 0 < (↑(n+1:ℕ):ℝ) / n from by positivity)
    rw [log_div (by positivity) pos.ne'] at q
    have b := mul_le_mul_of_nonneg_right q pos.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ pos.ne'] at b
    push_cast at *
    nlinarith

def freq (w : Fin n → A) (i : Fin n) : ℝ :=
  Fintype.card {j // w j = w i}

theorem freq_pos (w : Fin n → A) (i : Fin n) : 0 < freq w i := by
  have : Nonempty {j // w j = w i} := ⟨i,rfl⟩
  unfold freq
  exact_mod_cast (Fintype.card_pos (α := {j // w j = w i}))

theorem freq_le (w : Fin n → A) (i : Fin n) : freq w i ≤ n := by
  unfold freq
  have h := Fintype.card_le_of_injective (Subtype.val : {j // w j = w i} → Fin n) Subtype.val_injective
  rw [Fintype.card_fin] at h
  exact_mod_cast h

theorem orbitCount (w z : Fin n → A) :
    (∑ e : Equiv.Perm (Fin n), if w ∘ e = z then 1 else 0 : ℝ) ≤ ∏ i, freq w i := by
  let T := {e : Equiv.Perm (Fin n) // w ∘ e = z}
  by_cases ht : Nonempty T
  · obtain ⟨r⟩ := ht
    let φ : T → ((i : Fin n) → {j // w j = w i}) := fun e i =>
      ⟨e.val (r.val.symm i), by
        have eq : w ∘ e.val = w ∘ r.val := e.property.trans r.property.symm
        simpa using congrFun eq (r.val.symm i)⟩
    have inj : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      apply Equiv.ext; intro i
      simpa [φ] using congrArg Subtype.val (congrFun hab (r.val i))
    have bound := Fintype.card_le_of_injective φ inj
    rw [Fintype.card_pi] at bound
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    unfold freq
    rw [← Nat.cast_prod]
    exact_mod_cast bound
  · have h (e : Equiv.Perm (Fin n)) : w ∘ e ≠ z := fun eq => ht ⟨⟨e,eq⟩⟩
    simp only [h, if_false, Finset.sum_const_zero]
    exact Finset.prod_nonneg (fun i _ => (freq_pos w i).le)

variable [Fintype Ω] {p : Ω → ℝ}
def Exchangeable (p : Ω → ℝ) (W : Ω → Fin n → A) :=
  ∀ w (e : Equiv.Perm (Fin n)), mass p W (w ∘ e) = mass p W w

theorem pointMass (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    {W : Ω → Fin n → A} (ex : Exchangeable p W) (w : Fin n → A) :
    (n.factorial:ℝ) * mass p W w ≤ ∏ i, freq w i := by
  calc
    _ = ∑ e : Equiv.Perm (Fin n), mass p W (w ∘ e) := by
      simp_rw [ex w]
      simp [Fintype.card_perm]
    _ ≤ ∑ u, p u * ∏ i, freq w i := by
      unfold mass
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro u _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (orbitCount w (W u)) (hp u))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      by_cases h : w ∘ e = W u
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

theorem orbitDeficit (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    {W : Ω → Fin n → A} (ex : Exchangeable p W) :
    n * log (n:ℝ) - H p W ≤ n + ∑ i, ∑ u, p u * log (freq (W u) i) := by
  have pt (u : Ω) : p u * (n * log (n:ℝ) - -log (mass p W (W u))) ≤
      p u * ((n:ℝ) + ∑ i, log (freq (W u) i)) := by
    rcases (hp u).eq_or_lt with h | h
    · simp [← h]
    have mf := mass_pos hp W h
    have nf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have b := log_le_log (mul_pos nf mf) (pointMass hp ht ex (W u))
    rw [log_mul nf.ne' mf.ne', log_prod (fun i _ => (freq_pos _ i).ne')] at b
    exact mul_le_mul_of_nonneg_left (by linarith [factorial_lower n]) h.le
  have b := Finset.sum_le_sum (s := Finset.univ) (fun u _ => pt u)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ht, one_mul, Finset.mul_sum] at b
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun u i =>
    p u * log (freq (W u) i))] at b
  exact b

/-- A relation is the old component equivalence; only its row sizes are needed. -/
def size (r : Fin n → Fin n → Prop) (i : Fin n) : ℕ :=
  Fintype.card {j // r i j}

def overflow (p : Ω → ℝ) (R : Ω → Fin n → Fin n → Prop) (L : ℕ) : ℝ :=
  ∑ i, ∑ w, if L < size (R w) i then p w else 0

def accidental (r : Fin n → Fin n → Prop) (z : Fin n → A) (i j : Fin n) : ℝ :=
  if ¬r i j ∧ z j = z i then 1 else 0

theorem rowCost (z : Fin n → A) (r : Fin n → Fin n → Prop) (L : ℕ) (i : Fin n) :
    log (freq z i) ≤ (L:ℝ) + (∑ j, accidental r z i j) +
      (if L < size r i then log (n:ℝ) else 0) := by
  split
  · have h : 0 ≤ ∑ j, accidental r z i j :=
      Finset.sum_nonneg fun j _ => by unfold accidental; split <;> norm_num
    exact le_add_of_nonneg_of_le (by positivity) (log_le_log (freq_pos _ _) (freq_le _ _))
  · rename_i small
    have bound : freq z i ≤ (size r i : ℝ) + ∑ j, accidental r z i j := by
      unfold freq size
      rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.sum_boole, ← Finset.sum_boole,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : r i j <;> by_cases e : z j = z i <;> simp [accidental, h, e]
    have hL : (size r i : ℝ) ≤ L := by exact_mod_cast le_of_not_gt small
    linarith [log_le_sub_one_of_pos (freq_pos z i)]

/-- Alphabet size at least n: at most one expected accidental collision per row. -/
theorem deficit (hn : 0 < n) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    {W : Ω → Fin n → A} (ex : Exchangeable p W)
    (R : Ω → Fin n → Fin n → Prop)
    (rare : ∀ i j, (∑ u, p u * accidental (R u) (W u) i j) ≤ 1 / n) (L : ℕ) :
    n * log (n:ℝ) - H p W ≤ (n:ℝ) * (L+2:ℝ) + overflow p R L * log n := by
  have row (i : Fin n) : (∑ u, p u * log (freq (W u) i)) ≤ (L:ℝ) + 1 +
      (∑ u, if L < size (R u) i then p u else 0) * log n := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun u _ => mul_le_mul_of_nonneg_left (rowCost (W u) (R u) L i) (hp u))).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht, one_mul]
    apply add_le_add
    · apply add_le_add le_rfl
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (fun j _ => rare i j)).trans ?_
      simp [nsmul_eq_mul, hn.ne']
    · rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro u _
      split <;> simp
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, ← Finset.sum_mul] at b
  unfold overflow
  linarith [orbitDeficit hp ht ex]

end
end ContinualLearning.Info
