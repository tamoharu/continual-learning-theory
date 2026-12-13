import ContinualLearning.Exchange
import ContinualLearning.RandomGraphBridge

/-! The unseen vertices admit a multiplicative supermartingale.
An extraction discovers a binomial number of vertices without replacement. -/
namespace ContinualLearning.ER
open Finset Real
noncomputable section
variable {p d : ℝ}

lemma drawRemaining (hp : p ∈ Set.Icc (0:ℝ) 1) (y : ℝ) (n : ℕ) :
    draw p n (fun i => y^(n-i)) = (p+(1-p)*y)^n := by
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    rw [draw]
    have step : draw p n (fun i => y^(n+1-i)) = y * draw p n (fun i => y^(n-i)) := by
      have eq (i : ℕ) (h : i ≤ n) : y^(n+1-i) = y*y^(n-i)+0 := by
        rw [show n+1-i=n-i+1 by omega, pow_succ, mul_comm, add_zero]
      rw [← add_zero (y * draw p n _), ← drawAffine]
      exact le_antisymm (drawMono hp (fun i hi => (eq i hi).le))
        (drawMono hp (fun i hi => (eq i hi).ge))
    rw [step]
    simp only [Nat.succ_sub_succ_eq_sub, ih, pow_succ]
    ring

lemma noEdgeExp (p : ℝ) : (1-p) * exp p ≤ 1 := by
  have h : 1-p ≤ exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    (by rw [← exp_add, neg_add_cancel, Real.exp_zero])

lemma exploreExpMajor (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (k q u : ℕ) (f : ℕ → ℝ)
    (h : ∀ v ≤ u, f v ≤ (1+d*exp (p*((q+u-v:ℕ):ℝ)))^v) :
    explore p f k q u ≤ (1+d)^u := by
  induction k generalizing d q u with
  | zero =>
    cases q with
    | zero => simpa [explore] using h u le_rfl
    | succ q => simp only [explore]; positivity
  | succ k ih =>
    cases q with
    | zero => simpa [explore] using h u le_rfl
    | succ q =>
      rw [explore]
      calc
        _ ≤ draw p u (fun j => (1+d*exp p)^(u-j)) := by
          apply drawMono hp
          intro j hj
          apply ih (mul_nonneg hd (exp_pos p).le)
          intro v hv
          have eq : q+1+u-v = (q+j+(u-j)-v)+1 := by omega
          have h' := h v (by omega)
          rw [eq, Nat.cast_succ, mul_add, mul_one, add_comm _ p, Real.exp_add,
            ← mul_assoc d] at h'
          exact h'
        _ = (p+(1-p)*(1+d*exp p))^u := drawRemaining hp _ _
        _ ≤ _ := by
          apply pow_le_pow_left₀
          · exact add_nonneg hp.1 (mul_nonneg (sub_nonneg.mpr hp.2) (by positivity))
          · linarith [mul_le_mul_of_nonneg_left (noEdgeExp p) hd]

theorem exploreExp (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d) (k q u : ℕ) :
    explore p (fun v => (1+d*exp (p*((q+u-v:ℕ):ℝ)))^v) k q u ≤ (1+d)^u :=
  exploreExpMajor hp hd k q u _ (fun _ _ => le_rfl)

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {G : Ω → SimpleGraph V} {μ : Ω → ℝ}

theorem clusterExp (law : Law G μ p) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (i : V) :
    avg G μ (fun g => (1+d*exp (p*((cluster g univ {i}).card:ℝ)))^
      (Fintype.card V - (cluster g univ {i}).card)) ≤ (1+d)^(Fintype.card V - 1) := by
  let n := Fintype.card V
  let f := fun v : ℕ => (1+d*exp (p*((n-v:ℕ):ℝ)))^v
  have h := exploreGraph law (fun B _ => f B.card) f (fun _ _ _ _ => rfl)
    (fun B => by simp [avg, ← Finset.sum_mul, law.total])
    n (singleton_subset_iff.mpr (mem_univ i))
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_univ i)),
    card_univ, card_singleton] at h
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have bound := exploreExp hp hd n 1 (Fintype.card V - 1)
  rw [show 1+(Fintype.card V-1) = n by unfold n; omega] at bound
  rw [← show avg G μ (reward (fun B _ => f B.card) n univ {i}) = _ from h] at bound
  have eq (g : SimpleGraph V) :
      reward (fun B _ => f B.card) n univ {i} g =
        (1+d*exp (p*((cluster g univ {i}).card:ℝ)))^(n - (cluster g univ {i}).card) := by
    have hle : (cluster g univ {i}).card ≤ n := card_le_univ _
    simp only [reward,if_pos hle,f,card_sdiff_of_subset (subset_univ _),card_univ]
    rw [Nat.sub_sub_self hle]
  simpa only [avg,eq] using bound


section Bound
open Filter
open scoped Classical
variable {n : ℕ} {F : Ω → SimpleGraph (Fin n)} {ν : Ω → ℝ}

lemma card_size (g : SimpleGraph (Fin n)) (i : Fin n) :
    (cluster g univ {i}).card = Info.size g.Reachable i := by
  rw [cluster_univ, Info.size, Fintype.card_subtype]

theorem sizeExp (law : Law F ν p) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (i : Fin n) :
    avg F ν (fun g => (1+d*exp (p*(Info.size g.Reachable i:ℝ)))^
      (n - Info.size g.Reachable i)) ≤ (1+d)^(n - 1) := by
  simpa only [Fintype.card_fin,card_size] using clusterExp law hp hd i

lemma ratioExp {b c : ℝ} {l : ℕ} (hn : 0 < (n:ℝ)) (hl : l ≤ n)
    (hd : 0 ≤ d) (rate : b ≤ p * n)
    (tilt : log (1+d) + c ≤ (1-(l:ℝ)/n)*log (1+d*exp (b*((l:ℝ)/n)))) :
    exp (c*n) * (1+d)^n ≤ (1+d*exp (p*l))^(n-l) := by
  have hl' : (l:ℝ) ≤ n := by exact_mod_cast hl
  have ratio : b*((l:ℝ)/n) ≤ p*l := by
    calc
      _ ≤ (p*n)*((l:ℝ)/n) := mul_le_mul_of_nonneg_right rate (by positivity)
      _ = _ := by field_simp
  have pos : 0 < 1+d*exp (b*((l:ℝ)/n)) := by positivity
  have log_le := Real.log_le_log pos (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ratio) hd) 1)
  have step := mul_le_mul_of_nonneg_left
    (tilt.trans (mul_le_mul_of_nonneg_left log_le
      (sub_nonneg.mpr ((div_le_one hn).mpr hl')))) hn.le
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hn.ne'] at step
  have ht : exp (c*n + n * log (1+d)) ≤ exp (((n-l : ℕ):ℝ) * log (1+d*exp (p*l))) := by
    rw [Real.exp_le_exp, Nat.cast_sub hl]
    linarith
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_nat_mul,
    Real.exp_log (by positivity)] at ht
  exact ht

/-- A tilt valid on any set of component fractions bounds its probability. -/
theorem stopBound {b c : ℝ} (law : Law F ν p) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (i : Fin n) (rate : b ≤ p*n) (I : Set ℝ)
    (tilt : ∀ x ∈ I, log (1+d) + c ≤ (1-x)*log (1+d*exp (b*x))) :
    avg F ν (fun g => if (Info.size g.Reachable i:ℝ)/n ∈ I then 1 else 0) ≤
      exp (-(c*n)) / (1+d) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have pos : 0 < exp (c*n) * (1+d)^n := by positivity
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ ≤ avg F ν (fun g => (1+d*exp (p*(Info.size g.Reachable i:ℝ)))^
        (n - Info.size g.Reachable i)) := by
      unfold avg
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (law.nonnegative w)
      dsimp only
      split
      · rename_i H
        rw [mul_one]
        have hl : Info.size (F w).Reachable i ≤ n := by
          rw [← card_size]
          simpa using card_le_univ (cluster (F w) univ {i})
        exact ratioExp (by positivity) hl hd rate (tilt _ H)
      · rw [mul_zero]; positivity
    _ ≤ (1+d)^(n-1) := sizeExp law hp hd i
    _ = _ := by
      have e : (1+d)^n = (1+d)^(n-1)*(1+d) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [e, Real.exp_neg]
      field_simp


theorem stopSmall {b r δ d₁ d₂ c : ℝ} (law : Law F ν p) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (i : Fin n) (rate : b ≤ p*n)
    (hd₁ : 0≤d₁) (hd₂ : 0≤d₂) (he : 1/(1+d₁) = 1-r)
    (h₁ : ∀ x : ℝ, 0 ≤ x → x ≤ δ → log (1+d₁) ≤ (1-x)*log (1+d₁*exp (b*x)))
    (h₂ : ∀ x : ℝ, δ ≤ x → x ≤ r → log (1+d₂) + c ≤ (1-x)*log (1+d₂*exp (b*x))) :
    avg F ν (fun g => if (Info.size g.Reachable i:ℝ)/n ≤ r then 1 else 0) ≤
      1-r+exp (-(c*n)) := by
  have a := stopBound (c := 0) law hp hd₁ i rate (Set.Icc 0 δ)
    (fun x h => by simpa using h₁ x h.1 h.2)
  rw [zero_mul, neg_zero, Real.exp_zero, he] at a
  have d := stopBound (c := c) law hp hd₂ i rate (Set.Icc δ r) (fun x h => h₂ x h.1 h.2)
  have d' := d.trans (div_le_self (Real.exp_pos _).le (by linarith))
  refine le_trans ?_ (add_le_add a d')
  unfold avg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (law.nonnegative w)
  simp only [Set.mem_Icc]
  have nn : 0 ≤ (Info.size (F w).Reachable i:ℝ)/n := by positivity
  split_ifs <;> try norm_num
  rename_i hz hno hno'
  exact hno' ⟨le_of_not_ge (fun h => hno ⟨nn,h⟩), hz⟩

theorem giantLower {b r δ d₁ d₂ c : ℝ} (hr : 0 < r) (_hδ : 0<δ)
    (hd₁ : 0≤d₁) (hd₂ : 0≤d₂) (hc : 0<c) (he : 1/(1+d₁) = 1-r)
    (h₁ : ∀ x : ℝ, 0 ≤ x → x ≤ δ → log (1+d₁) ≤ (1-x)*log (1+d₁*exp (b*x)))
    (h₂ : ∀ x : ℝ, δ ≤ x → x ≤ r → log (1+d₂) + c ≤ (1-x)*log (1+d₂*exp (b*x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {Ω : Type} [Fintype Ω] {G : Ω → SimpleGraph (Fin n)}
      {μ : Ω → ℝ} {p : ℝ}, Law G μ p → p ∈ Set.Icc (0:ℝ) 1 → b ≤ p * (n:ℝ) →
      ∀ i : Fin n, r * (r - ε) ≤ avg G μ (fun g => (Info.size g.Reachable i:ℝ) / (n:ℝ)) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [h.eventually (gt_mem_nhds hε)] with N hN
  change exp (-(c*N)) < ε at hN
  intro U _ H μ p law hp rate i
  let s := fun g : SimpleGraph (Fin N) => (Info.size g.Reachable i:ℝ)/N
  let t := fun g => if s g ≤ r then (1:ℝ) else 0
  have small : avg H μ t ≤ 1-r+ε := (stopSmall law hp i rate hd₁ hd₂ he h₁ h₂).trans
    (add_le_add le_rfl hN.le)
  calc
    _ ≤ r * (1 - avg H μ t) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    _ ≤ avg H μ s := by
      have one : 1 = ∑ w, μ w * (1:ℝ) := by simp [law.total]
      unfold avg
      rw [one, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      rw [← mul_sub, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (law.nonnegative w)
      unfold t
      split
      · simp only [sub_self, mul_zero]
        unfold s
        positivity
      · rename_i hgt
        simpa using (le_of_not_ge hgt)

end Bound
end
end ContinualLearning.ER
