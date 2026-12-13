import ContinualLearning.RandomGraphLimit
import Mathlib.Data.Nat.Log

namespace ContinualLearning.ER
open Filter Topology Real
noncomputable section

def cost (n g q L : ℕ) (a : ℝ) : ℝ :=
  ((n:ℝ) * (Real.log g + L + 2) +
      n * tail n (a / ((n:ℝ)-1)) L * Real.log n + q * Real.log 2) /
    ((Nat.log g n : ℝ) + 1)

def ceiling (n g q L K : ℕ) (a b : ℝ) : ℝ :=
  1/(g:ℝ) + (1-1/(g:ℝ)) * pairTail n (b/((n:ℝ)-1)) K +
    (1-1/(g:ℝ)) * ((K-1:ℝ)/((n:ℝ)-1)) +
    Real.sqrt ((K:ℝ) * cost n g q L a / ((n:ℝ)-1))


/-- Rewrite multiplication by the number of replicas as a logarithmic gain. -/
lemma logGain {n g : ℕ} (hn : 1 < n) (hg : 2 ≤ g) :
    Real.log n ≤ ((Nat.log g n : ℝ)+1) * Real.log g := by
  have h : (n:ℝ) ≤ (g:ℝ) ^ (Nat.log g n).succ :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self hg n).le
  have pos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  simpa [Real.log_pow] using Real.log_le_log pos h

/-- Given any target deficit per vertex, a fixed old-component cutoff and a
positive bit rate suffice uniformly over all smaller budgets. -/
theorem costBound {g : ℕ} (hg : 2 ≤ g) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (L : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      (q:ℝ) ≤ c*n*Real.log n → cost n g q L a ≤ δ*n := by
  have lg : 0 < Real.log g := Real.log_pos (by exact_mod_cast (show 1 < g by omega))
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := δ / (3 * Real.log g)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨L,hL⟩ := tight a ha.1 ha.2 t ht
  refine ⟨L,t / Real.log 2, by positivity, ?_⟩
  have grows := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,hL,
    grows.eventually (eventually_ge_atTop ((Real.log g + L + 2) / t))] with n hn htail big
  intro q hq
  have ln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have one := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp big) (Nat.cast_nonneg (α:=ℝ) n)
  have two := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (α:=ℝ) n)) ln.le
  have three : (q:ℝ)*Real.log 2 ≤ t*n*Real.log n := by
    apply (mul_le_mul_of_nonneg_right hq l2.le).trans
    apply le_of_eq
    field_simp
  have four := mul_le_mul_of_nonneg_left (logGain hn hg)
    (show 0 ≤ 3*t*n by positivity)
  have five : 3*t*Real.log g = δ := by unfold t; field_simp
  have six := congrArg (fun x : ℝ => x*n*((Nat.log g n : ℝ)+1)) five
  simp only [Function.comp_apply] at one
  dsimp only at six
  unfold cost
  rw [div_le_iff₀ (by positivity)]
  linarith only [one, two, three, four, six]

theorem rate {g : ℕ} (hg : 2 ≤ g) (a b ρ : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      (q:ℝ) ≤ c*n*Real.log n → ∀ score : ℝ,
      (∀ L K : ℕ, 1 ≤ K → score ≤ ceiling n g q L K a b) →
      score ≤ 1/(g:ℝ)+(1-1/(g:ℝ))*ρ^2+ε := by
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨K, hK, pair⟩ :=
    ((eventually_ge_atTop 1).and (largePair b ρ hb hρ maximal (ε/3) h3)).exists
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  obtain ⟨L,c,hc,costEv⟩ := costBound hg a ha ((ε/3)^2/(2*K)) (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [pair, costEv, eventually_ge_atTop 2,
    (sparseProb ((K:ℝ)-1)).eventually_lt_const h3] with n ph ch hn err
  intro q hq score ub
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have gp : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have u : 0 ≤ 1-1/(g:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) gp |>.trans (by norm_num))
  have v : 1-1/(g:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have h := mul_le_mul_of_nonneg_left (ch q hq) kp.le
  have rad : Real.sqrt (K * cost n g q L a / (n-1:ℝ)) ≤ ε/3 := by
    rw [Real.sqrt_le_iff, div_le_iff₀ (by linarith : (0:ℝ) < n - 1)]
    refine ⟨h3.le, h.trans ?_⟩
    have eq : (K:ℝ) * ((ε/3)^2/(2*K)*n) = (ε/3)^2 * n / 2 := by field_simp
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_left n2 (sq_nonneg (ε/3))]
  apply (ub L K hK).trans
  unfold ceiling
  linarith only [rad, mul_le_mul_of_nonneg_left ph u, mul_le_mul_of_nonneg_left err.le u,
    mul_le_mul_of_nonneg_right v h3.le]

end
end ContinualLearning.ER
