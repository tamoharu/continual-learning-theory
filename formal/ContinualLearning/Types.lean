import ContinualLearning.JensenRows
import ContinualLearning.Bound
import ContinualLearning.Multinomial
import ContinualLearning.Stabilizer

/-! The finite method-of-types inequality of §3, with no large-alphabet
or asymptotic restriction. All entropies and logarithms here use nats. -/
namespace ContinualLearning.Info
open Real
noncomputable section
variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A] {p : Ω → ℝ} {n : ℕ}

theorem typeDeficit (hn : 0 < n) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    {W : Ω → Fin n → A} (ex : Exchangeable p W) :
    let k := (Fintype.card A:ℝ)
    n * log k - H p W ≤ k * log ((n:ℝ)+1) +
      ∑ u, p u * ∑ i, log (k * freq (W u) i / n) := by
  intro k
  have nk : 0 < k := by unfold k; positivity
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have nf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have pt (u : Ω) : p u * (n * log k - -log (mass p W (W u))) ≤
      p u * (k * log ((n:ℝ)+1) + ∑ i, log (k * freq (W u) i / n)) := by
    rcases (hp u).eq_or_lt with h | h
    · simp [← h]
    have mf := mass_pos hp W h
    have cmp := typeBound _ (hist_sum (W u))
    rw [hist_prod] at cmp
    have raw : (n:ℝ)^n * mass p W (W u) ≤
        ((n:ℝ)+1)^(Fintype.card A) * ∏ i, freq (W u) i := by
      apply le_of_mul_le_mul_left _ nf
      calc
        _ = (n:ℝ)^n * ((n.factorial:ℝ) * mass p W (W u)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exactMass hp ht ex _) (by positivity)
        _ ≤ _ := cmp
        _ = _ := by ring
    have b := log_le_log (mul_pos (pow_pos nn n) mf) raw
    rw [log_mul (by positivity) mf.ne', log_mul (by positivity)
      (Finset.prod_pos (fun i _ => freq_pos (W u) i)).ne', log_pow, log_pow,
      log_prod (fun i _ => (freq_pos _ i).ne')] at b
    have eq (i : Fin n) : log (k * freq (W u) i / n) = log k + log (freq (W u) i) - log n := by
      have f := freq_pos (W u) i
      rw [log_div (by positivity) nn.ne',log_mul nk.ne' f.ne']
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ h.le
    unfold k
    linarith
  have s := Finset.sum_le_sum (s := Finset.univ) (fun u _ => pt u)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ht, one_mul] at s
  exact s

end
end ContinualLearning.Info

namespace ContinualLearning.Info
open Real
noncomputable section
variable {Ω A : Type} [Fintype Ω] [Fintype A] [Group A] {p : Ω → ℝ} {n : ℕ}

/-- The deficit for k independent uniform colors on exchangeable components. -/
theorem colourDeficit (hn : 0 < n) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    {idx : Ω → Fin n → Fin n} (sym : Symmetric p idx) :
    let k := (Fintype.card A:ℝ)
    n * log k - H (extend p (Fin n → A)) (rows idx) ≤ k * log ((n:ℝ)+1) +
      ∑ u, p u * ∑ i, log (1 + (k-1) * size (rel idx u) i / n) := by
  intro k
  have ex : Exchangeable (extend p (Fin n → A)) (rows idx) := rows_ex sym
  refine (typeDeficit hn (ext_nn hp) (ext_sum ht) ex).trans (add_le_add_right ?_ _)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro u _
  simp only [extend, rows, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have per := mul_le_mul_of_nonneg_left (row_jensen (A := A) hn (idx u) i) (hp u)
  rw [Finset.mul_sum] at per
  simp only [← mul_assoc,mul_one_div] at per
  exact per
end
end ContinualLearning.Info

namespace ContinualLearning.ER
open Real Info
noncomputable section
variable {n m q : ℕ} {Ω Ξ G S : Type} [Fintype Ω] [Fintype Ξ]
  [Group G] [Fintype G] [Fintype S] {a b : ℝ}
  {A : Ω → Net n} {μ : Ω → ℝ} {B : Ξ → Net n} {ν : Ξ → ℝ}

def penalty (A : Ω → Net n) (μ : Ω → ℝ) (g m q : ℕ) :=
  let k := (g:ℝ)^m
  (k * log ((n:ℝ)+1) + avg A μ (fun D =>
    ∑ i, log (1 + (k-1) * size D.Reachable i / n)) + q * log 2) / m

theorem finiteEntropy (first : Law A μ a) (hn : 0 < n)
    (budget : Fintype.card S ≤ 2^q) (c : Fin m)
    (s : Ω × Equiv.Perm (Fin n) → S) :
    n * log (Fintype.card G : ℝ) - condH (extend (extend μ (Equiv.Perm (Fin n)))
      (Fin n → Fin m → G)) (col (idxOf A) c) (side s) ≤ penalty A μ (Fintype.card G) m q := by
  let p := extend μ (Equiv.Perm (Fin n))
  have sym : Symmetric p (idxOf A) := symmetrize μ (fun w => Prediction.representative (A w))
  have d := colourDeficit (A := Fin m → G) hn (ext_nn first.nonnegative) (ext_sum first.total) sym
  have e := columnLoss (G := G) (ext_nn first.nonnegative) (ext_sum first.total)
    (idxOf A) s c q budget
  have mp : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt c.isLt)
  unfold penalty
  apply (le_div_iff₀ mp).mpr
  rw [← permAverage first]
  dsimp only at d
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, sameId] at d
  rw [mul_comm]
  refine e.trans (add_le_add_left ?_ _)
  rw [mul_left_comm]
  exact d

/-- The manuscript's finite bound for every m ≥ 1 and K ≥ 1. Neither
the edge probability nor the number of colors needs an asymptotic regime. -/
theorem manuscriptBound (first : Law A μ a) (second : Law B ν b) (hn : 1 < n)
    (budget : Fintype.card S ≤ 2^q) (enc : Write S G n) (dec : Read S G n)
    (hm : 0 < m) (K : ℕ) (hK : 1 ≤ K) :
    let g := Fintype.card G
    success A μ B ν enc dec ≤ level g (pairTail n b K)
      + (1-1/(g:ℝ))*((K-1:ℝ)/((n:ℝ)-1)) +
        √((K:ℝ) * penalty A μ g m q / ((n:ℝ)-1)) :=
  finiteOf first second hn ⟨0,hm⟩ (finiteEntropy first (by omega) budget _) enc dec K hK

end
end ContinualLearning.ER
