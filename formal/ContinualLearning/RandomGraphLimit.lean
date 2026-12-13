import ContinualLearning.RandomGraph
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
The finite truncation step of the random graph converse. No assumptions on a
mean component size or convergence of the component law are required.
-/
namespace ContinualLearning.ER
open Filter Topology
noncomputable section

lemma sparseProb (a : ℝ) : Tendsto (fun n : ℕ => a/((n:ℝ)-1)) atTop (𝓝 0) := by
  apply Tendsto.const_div_atTop
  simpa only [sub_eq_add_neg] using
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma sparseValid (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, a / ((n:ℝ)-1) ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [(sparseProb a).eventually_lt_const zero_lt_one,
    eventually_gt_atTop 1] with n hn h
  exact ⟨div_nonneg ha (sub_nonneg.mpr (by exact_mod_cast h.le)), hn.le⟩

lemma lowerGeneral (p : ℕ → ℝ) (b x y : ℝ)
    (lim : Tendsto (fun n => p n * ((n:ℝ)-1)) atTop (𝓝 b))
    (h : y < x * Real.exp (-b*(1-y))) :
    ∀ᶠ n : ℕ in atTop, y ≤ x * (1-p n+p n*y)^(n-1) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ) * (-p (n+1)*(1-y))) atTop (𝓝 (-b*(1-y))) := by
    have t' := ((lim.comp (tendsto_add_atTop_nat 1)).neg).mul_const (1-y)
    apply t'.congr
    intro n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring
  have u : Tendsto (fun n : ℕ => x * (1-p n+p n*y)^(n-1)) atTop
      (𝓝 (x * Real.exp (-b*(1-y)))) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply ((Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => -p (n+1)*(1-y)) t).const_mul x).congr
    intro n
    rw [Nat.add_sub_cancel]
    ring
  exact (u.eventually_const_lt h).mono fun _ e => e.le

lemma sparseLimit (a : ℝ) :
    Tendsto (fun n : ℕ => a/((n:ℝ)-1) * ((n:ℝ)-1)) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact (div_mul_cancel₀ _ (sub_pos.mpr (by exact_mod_cast hn : 1 < (n:ℝ))).ne').symm

lemma vanishing (p : ℕ → ℝ) (b : ℝ)
    (lim : Tendsto (fun n => p n * ((n:ℝ)-1)) atTop (𝓝 b)) :
    Tendsto p atTop (𝓝 0) := by
  have grows : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply (lim.div_atTop grows).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact mul_div_cancel_right₀ _ (sub_pos.mpr (by exact_mod_cast hn : 1 < (n:ℝ))).ne'

theorem tailGeneral (p : ℕ → ℝ) (b ρ : ℝ)
    (hp : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1)
    (lim : Tendsto (fun n => p n * ((n:ℝ)-1)) atTop (𝓝 b)) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, tail n (p n) K ≤ ρ + ε := by
  by_cases triv : 1 ≤ ρ + ε
  · exact Eventually.of_forall fun k => (hp).mono fun n hn =>
      (sub_le_self _ (smallBounds hn k 1 (n-1)).1).trans triv
  let r := ρ + ε/2
  have hr : r < 1 := by unfold r; linarith
  have rρ : ρ < r := by unfold r; linarith
  have lt : 1 - r < Real.exp (-b*r) := by
    by_contra! no
    let F := fun t : ℝ => 1 - Real.exp (-b*t) - t
    have hF : Continuous F := by unfold F; fun_prop
    have pos : 0 ≤ F r := by unfold F; linarith
    have neg : F 1 ≤ 0 := by unfold F; linarith [Real.exp_pos (-b * 1)]
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' hr.le hF.continuousOn
      (show (0:ℝ) ∈ Set.Icc (F 1) (F r) from ⟨neg, pos⟩)
    exact (rρ.trans_le ht.1).not_ge
      (maximal t ⟨hρ.1.trans (rρ.le.trans ht.1), ht.2⟩ (sub_eq_zero.mp eq).symm)
  let y := 1-r
  have hy : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(sub_pos.mpr hr).le, sub_le_self _ (hρ.1.trans rρ.le)⟩
  have divlt := (div_lt_one (Real.exp_pos (-b*r))).mpr lt
  obtain ⟨x,hx,hx1⟩ := exists_between divlt
  have hx0 : 0 ≤ x := (div_nonneg hy.1 (Real.exp_pos _).le).trans hx.le
  have test : y < x * Real.exp (-b*(1-y)) := by
    rw [show 1-y = r by unfold y; ring]
    exact (div_lt_iff₀ (Real.exp_pos _)).mp hx
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).eventually_lt_const
    (half_pos hε)] with K hK
  filter_upwards [hp, lowerGeneral p b x y lim test] with n hp step
  have h := smallPotential hp ⟨hx0,hx1.le⟩ hy step K 1 (n-1) le_rfl
  rw [pow_one] at h
  unfold tail
  unfold y r at h
  linarith

theorem tailUpper (b ρ : ℝ) (hb : 0 ≤ b) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, tail n (b / ((n:ℝ)-1)) K ≤ ρ + ε := by
  exact tailGeneral _ b ρ (sparseValid b hb) (sparseLimit b) hρ maximal ε hε

theorem tight (a : ℝ) (ha : 0 ≤ a) (hle : a ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, tail n (a / ((n:ℝ)-1)) K ≤ ε := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (eq : x = 1 - Real.exp (-a*x)) : x ≤ 0 := by
    by_contra! hpos
    by_cases h0 : a = 0
    · simp [h0] at eq
      linarith
    have lt := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr h0) hpos.ne')
    nlinarith
  simpa using (tailUpper a 0 ha ⟨le_rfl, zero_le_one⟩ h ε hε).exists

theorem pairGeneral (p : ℕ → ℝ) (b ρ : ℝ)
    (hp : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1)
    (lim : Tendsto (fun n => p n * ((n:ℝ)-1)) atTop (𝓝 b)) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, pairTail n (p n) K ≤ ρ^2 + ε := by
  filter_upwards [tailGeneral p b ρ hp lim hρ maximal (ε/4) (by positivity)] with K hK
  have err := ((sparseProb K).add ((vanishing p b lim).const_mul ((K:ℝ)*K)))
  simp only [mul_zero, add_zero] at err
  filter_upwards [hK, hp, err.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 1] with n bound hp e hn
  have t1 : tail n (p n) K ≤ 1 :=
    sub_le_self _ (smallBounds hp K 1 (n-1)).1
  have t0 : 0 ≤ tail n (p n) K :=
    sub_nonneg.mpr (smallBounds hp K 1 (n-1)).2
  apply (pairCoupling (K := K) hp hn).trans
  have h := mul_le_mul_of_nonneg_right bound (add_nonneg t0 hρ.1)
  nlinarith [hρ.2]

theorem largePair (b ρ : ℝ) (hb : 0 ≤ b) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, pairTail n (b / ((n:ℝ)-1)) K ≤ ρ^2 + ε := by
  exact pairGeneral _ b ρ (sparseValid b hb) (sparseLimit b) hρ maximal ε hε

theorem pairUpper (b ρ : ℝ) (hb : 0 ≤ b) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (maximal : ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, pairTail n (b / ((n:ℝ)-1)) K ≤ ρ^2 + ε := by
  exact (largePair b ρ hb hρ maximal ε hε).exists

end
end ContinualLearning.ER
