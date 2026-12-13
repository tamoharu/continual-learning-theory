import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The empirical count vector is a mode of the multinomial distribution
with its own empirical probabilities. Work in naturals before casting to reals,
so the inequalities include empty samples and symbols with zero frequency. -/
namespace ContinualLearning.Info
open Finset
open scoped Classical

/-- The sequence t^j / j! increases up to j=t and decreases thereafter. -/
theorem powerMode (t j : ℕ) : t^j * t.factorial ≤ t^t * j.factorial := by
  rcases le_total j t with h|h
  · have bound (k : ℕ) (hk : j ≤ k) (kt : k ≤ t) :
        t^j * k.factorial ≤ t^k * j.factorial := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        rw [Nat.factorial_succ, pow_succ]
        simpa only [mul_comm, mul_left_comm, mul_assoc] using
          Nat.mul_le_mul (ih (Nat.le_of_succ_le kt)) kt
    exact bound t h le_rfl
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      rw [Nat.factorial_succ, pow_succ]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        Nat.mul_le_mul ih (Nat.le_succ_of_le h)

variable {A : Type} [Fintype A] {n : ℕ}

theorem typeCount (A : Type) [Fintype A] (n : ℕ) :
    (piAntidiag (univ : Finset A) n).card ≤ (n+1)^(Fintype.card A) := by
  let T := piAntidiag (univ : Finset A) n
  have bound (k : T) (a : A) : k.val a ≤ n :=
    (single_le_sum (f := k.val) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans
      (mem_piAntidiag.mp k.property).1.le
  let code : T → A → Fin (n+1) := fun k a => ⟨k.val a, Nat.lt_succ_of_le (bound k a)⟩
  have inj : Function.Injective code := by
    intro k l h
    exact Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))
  simpa [T, Fintype.card_fun] using Fintype.card_le_of_injective code inj

theorem multinomialTerm (f k : A → ℕ) (total : ∑ i, k i = n) :
    (Nat.multinomial univ k * ∏ i, f i ^ k i) * (∏ i, (f i).factorial) ≤
      n.factorial * ∏ i, f i ^ f i := by
  have b := prod_le_prod' (s := univ) (fun i _ => powerMode (f i) (k i))
  rw [prod_mul_distrib, prod_mul_distrib] at b
  have h := Nat.mul_le_mul_right (Nat.multinomial univ k) b
  rw [mul_assoc (∏ i, f i ^ f i), Nat.multinomial_spec, total] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem typeBoundNat (f : A → ℕ) (tot : ∑ a, f a = n) :
    n^n * (∏ a, (f a).factorial) ≤
      (n+1)^(Fintype.card A) * n.factorial * (∏ a, f a ^ f a) := by
  have expand := sum_pow_eq_sum_piAntidiag univ f n
  rw [tot] at expand
  rw [expand, Finset.sum_mul, mul_assoc]
  simp only [Nat.cast_id]
  refine (sum_le_card_nsmul _ _ _ (fun k hk =>
    multinomialTerm f k (mem_piAntidiag.mp hk).1)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (typeCount A n)

theorem typeBound (f : A → ℕ) (tot : ∑ a, f a = n) :
    (n:ℝ)^n * (∏ a, ((f a).factorial : ℝ)) ≤
      ((n:ℝ)+1)^(Fintype.card A) * (n.factorial:ℝ) * (∏ a, (f a : ℝ)^(f a)) := by
  exact_mod_cast typeBoundNat f tot

end ContinualLearning.Info
