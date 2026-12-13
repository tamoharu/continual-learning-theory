import ContinualLearning.PredictionEntropy
namespace ContinualLearning.Prediction

open Real
open scoped Classical
variable {V : Type} [Fintype V] {r : ℕ}

noncomputable def pairMean (f : V → V → ℝ) : ℝ :=
  ((∑ i, ∑ j, f i j) - ∑ i, f i i) /
    ((Fintype.card V:ℝ) * (Fintype.card V - 1:ℝ))

theorem pairLinear (f g : V → V → ℝ) (a b c : ℝ) (hn : 1 < (Fintype.card V:ℝ)) :
    pairMean (fun i j => a * f i j + b * g i j + c) =
      a * pairMean f + b * pairMean g + c := by
  have h1 : 0 < (Fintype.card V:ℝ) := by linarith
  have h2 : 0 < (Fintype.card V:ℝ) - 1 := by linarith
  unfold pairMean
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

theorem pairMono {f g : V → V → ℝ} (hn : 1 < (Fintype.card V:ℝ))
    (h : ∀ i j, i ≠ j → f i j ≤ g i j) : pairMean f ≤ pairMean g := by
  have h1 : 0 < (Fintype.card V:ℝ) := by linarith
  have h2 : 0 < (Fintype.card V:ℝ) - 1 := by linarith
  unfold pairMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have row := Finset.sum_le_sum (s := Finset.univ)
    (f := fun j => f i j - if i = j then f i j else 0)
    (g := fun j => g i j - if i = j then g i j else 0)
    (fun j _ => by by_cases e : i = j <;> simp [e, fun hj => h i j hj])
  simpa only [Finset.sum_sub_distrib, Fintype.sum_ite_eq] using row

theorem pairSq (hn : 1 < (Fintype.card V:ℝ)) (f : V → V → ℝ) :
    pairMean f ^ 2 ≤ pairMean (fun i j => (f i j)^2) := by
  have pos := pairMono (f := fun _ _ => 0)
    (g := fun i j => 1 * (f i j)^2 + (-2*pairMean f) * f i j + (pairMean f)^2) hn
    (fun i j _ => by nlinarith [sq_nonneg (f i j - pairMean f)])
  rw [pairLinear (fun i j => (f i j)^2) f 1 (-2*pairMean f) _ hn] at pos
  have z : pairMean (fun _ _ : V => (0:ℝ)) = 0 := by simp [pairMean]
  rw [z] at pos
  linarith

theorem pairHalf (hn : 1 < (Fintype.card V:ℝ)) (f : V → ℝ) :
    pairMean (fun i j => (f i + f j) / 2) = (∑ i, f i) / Fintype.card V := by
  have h1 : 0 < (Fintype.card V:ℝ) := by linarith
  have h2 : 0 < (Fintype.card V:ℝ) - 1 := by linarith
  unfold pairMean
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

noncomputable def size (c : V → Fin r) (t : Fin r) : ℝ :=
  ∑ i, if c i = t then 1 else 0

noncomputable def credit (c : V → Fin r) (d : Fin r → ℝ) (k : ℝ) (i : V) :=
  if size c (c i) ≤ k then d (c i) else 0

theorem sumCredit (c : V → Fin r) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j)
    {k : ℝ} (hk : 1 ≤ k) :
    (∑ i, credit c d k i) ≤ k * ∑ j, d j := by
  let f : Fin r → ℝ := fun t => if size c t ≤ k then d t else 0
  have eq : (∑ i, credit c d k i) = ∑ t, size c t * f t := by
    unfold size
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    rfl
  rw [eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold f
  split
  · rename_i e
    exact mul_le_mul_of_nonneg_right e (hd j)
  · rw [mul_zero]
    exact mul_nonneg (by linarith) (hd j)


noncomputable def large (c : V → Fin r) (k : ℝ) (i j : V) : ℝ :=
  if k < size c (c i) ∧ k < size c (c j) then 1 else 0

noncomputable def smallSame (c : V → Fin r) (k : ℝ) (i j : V) : ℝ :=
  if size c (c i) ≤ k then if c j = c i then 1 else 0 else 0

theorem smallMean (c : V → Fin r) (hn : 1 < (Fintype.card V:ℝ)) {k : ℝ} (hk : 1 ≤ k) :
    pairMean (smallSame c k) ≤ (k - 1)/((Fintype.card V:ℝ)-1) := by
  have h1 : 0 < (Fintype.card V:ℝ) := by linarith
  have h2 : 0 < (Fintype.card V:ℝ) - 1 := by linarith
  unfold pairMean
  rw [div_le_div_iff₀ (mul_pos h1 h2) h2, ← Finset.sum_sub_distrib]
  have h (i : V) : (∑ j, smallSame c k i j) - smallSame c k i i ≤ k - 1 := by
    unfold smallSame
    rw [Finset.sum_ite_irrel]
    split
    · rename_i e
      simpa [size] using e
    · simp [hk]
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at u
  exact (mul_le_mul_of_nonneg_right u h2.le).trans_eq (by ring)

theorem averageAdvantage (c : V → Fin r) (hn : 1 < (Fintype.card V:ℝ))
    {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) {k : ℝ} (hk : 1 ≤ k)
    {D : ℝ} (hdSum : ∑ j, d j ≤ D) :
    pairMean (fun i j => √((credit c d k i + credit c d k j)/2)) ≤
      √(k * D / ((Fintype.card V:ℝ) - 1)) := by
  have h1 : 0 < (Fintype.card V:ℝ) := by linarith
  have h2 : 0 < (Fintype.card V:ℝ) - 1 := by linarith
  have nn (i : V) : 0 ≤ credit c d k i := by unfold credit; split; exact hd _; exact le_rfl
  apply Real.le_sqrt_of_sq_le
  apply (pairSq hn _).trans
  have sq (i j : V) : (√((credit c d k i + credit c d k j)/2))^2 =
      (credit c d k i + credit c d k j)/2 :=
    Real.sq_sqrt (div_nonneg (add_nonneg (nn i) (nn j)) (by norm_num))
  simp_rw [sq]
  rw [pairHalf hn]
  have kk : 0 ≤ k := by linarith
  have m := (sumCredit c hd hk).trans (mul_le_mul_of_nonneg_left hdSum kk)
  have m0 : 0 ≤ k*D := le_trans (Finset.sum_nonneg (fun _ _ => nn _)) m
  exact (div_le_div_of_nonneg_right m h1.le).trans
    (div_le_div_of_nonneg_left m0 h2 (by linarith))

/-- The last component in the order has at most K vertices whenever the two
endpoints are not both in components larger than K. -/
theorem aggregate {a : V → V → ℝ} (unit : ∀ i j, a i j ≤ 1) (c : V → Fin r)
    (sorted : Antitone (size c)) (hn : 1 < (Fintype.card V:ℝ)) {b : ℝ} (hb : b ≤ 1)
    {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) {k : ℝ} (hk : 1 ≤ k)
    {D : ℝ} (hdSum : ∑ j, d j ≤ D)
    (matchBound : ∀ i j, c i ≠ c j → a i j ≤ b + √(d (max (c i) (c j))/2)) :
    pairMean a ≤ b + (1-b) * pairMean (large c k) +
      (1-b) * ((k-1)/((Fintype.card V:ℝ)-1)) +
      √(k * D / ((Fintype.card V:ℝ)-1)) := by
  let h := fun i j => (1-b) * large c k i j + (1-b) * smallSame c k i j + b
  let t := fun i j => √((credit c d k i + credit c d k j)/2)
  have base (i j : V) : b ≤ h i j := by
    have l : 0 ≤ large c k i j := by unfold large; split <;> simp
    have s : 0 ≤ smallSame c k i j := by unfold smallSame; split_ifs <;> simp
    unfold h
    have := sub_nonneg.mpr hb
    exact le_add_of_nonneg_left (by positivity)
  have le (i j : V) (_ : i ≠ j) : a i j ≤ 1*h i j + 1*t i j + 0 := by
    have tn : 0 ≤ t i j := Real.sqrt_nonneg _
    by_cases big : k < size c (c i) ∧ k < size c (c j)
    · have e : h i j = 1 := by simp [h, large, smallSame, big, not_le.mpr big.1]
      linarith [unit i j]
    by_cases eq : c i = c j
    · have l : size c (c i) ≤ k := le_of_not_gt (fun hi => big ⟨hi, eq ▸ hi⟩)
      have e : h i j = 1 := by simp [h, large, smallSame, l, eq.symm, not_lt.mpr l]
      linarith [unit i j]
    have small : size c (max (c i) (c j)) ≤ k :=
      le_of_not_gt fun gt => big ⟨gt.trans_le (sorted (le_max_left _ _)),
        gt.trans_le (sorted (le_max_right _ _))⟩
    have nn (x : V) : 0 ≤ credit c d k x := by unfold credit; split; exact hd _; exact le_rfl
    have bd : d (max (c i) (c j)) ≤ credit c d k i + credit c d k j := by
      rcases le_total (c i) (c j) with e|e
      · rw [max_eq_right e] at small ⊢
        rw [show credit c d k j = d (c j) from if_pos small]
        exact le_add_of_nonneg_left (nn i)
      · rw [max_eq_left e] at small ⊢
        rw [show credit c d k i = d (c i) from if_pos small]
        exact le_add_of_nonneg_right (nn j)
    have r : √(d (max (c i) (c j))/2) ≤ t i j :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right bd (by norm_num))
    linarith [matchBound i j eq, base i j]
  have avg := pairMono hn le
  rw [pairLinear h t 1 1 0 hn] at avg
  have hEq : pairMean h =
      (1-b)*pairMean (large c k) + (1-b)*pairMean (smallSame c k) + b :=
    pairLinear _ _ _ _ _ hn
  rw [hEq] at avg
  linarith [averageAdvantage c hn hd hk hdSum,
    mul_le_mul_of_nonneg_left (smallMean c hn hk) (sub_nonneg.mpr hb)]

open ContinualLearning.Info
variable {Ω G C L Z : Type} [Fintype Ω] [Fintype C] [Fintype L] [Fintype G] [One G]

/-- Finite prediction bound of graph_bits §4 conditional on the second graph.
Its root coordinates are an ordered partition, an observation and recoverable roots. -/
theorem fixedBound {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (c : V → Fin r) (s : Ω → C) (obs : Ω → L) (roots : Ω → Fin r → G) (z : Ω → Z)
    (target guess : V → V → Ω → G)
    (decode : ∀ u v, s u = s v → obs u = obs v → roots u = roots v → z u = z v)
    (budget : log (Fintype.card L) ≤
       (Fintype.card V:ℝ)*log (Fintype.card G) - r*log (Fintype.card G))
    (witness : ∀ i j, c i ≠ c j → ∃ f : (L × C) × (Fin r → G) → G,
       ∀ w, target i j w = guess i j w →
         roots w (max (c i) (c j)) = f (view (pair obs s) roots (max (c i) (c j)).val w))
    (sorted : Antitone (size c)) (hn : 1 < (Fintype.card V:ℝ)) {k : ℝ} (hk : 1 ≤ k) :
    let b := 1 / (Fintype.card G : ℝ)
    let n := (Fintype.card V : ℝ)
    let D := n * log (Fintype.card G) - condH p z s
    pairMean (fun i j => accuracy p (target i j) (guess i j)) ≤
      b + (1-b) * pairMean (large c k) + (1-b) * ((k-1)/(n-1)) + √(k * D / (n-1)) := by
  have unit : ∀ i j, accuracy p (target i j) (guess i j) ≤ 1 := by
    intro i j
    refine le_trans ?_ ht.le
    apply Finset.sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact hp w
  have one : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  refine aggregate unit c sorted hn (one_div_le_one_div_of_le zero_lt_one one |>.trans
    (by norm_num)) (deficit_nonneg hp ht _ _) hk
    (totalDeficit hp ht s obs roots z _ decode budget) ?_
  intro i j ne
  obtain ⟨f, h⟩ := witness i j ne
  let t := max (c i) (c j)
  have pin := conditionalPinsker hp ht (fun w => roots w t) (view (pair obs s) roots t.val) f
  refine le_trans (b := accuracy p (fun w => roots w t) (f ∘ view (pair obs s) roots t.val)) ?_ ?_
  · apply Finset.sum_le_sum
    intro w _
    by_cases hit : target i j w = guess i j w
    · simp [t, hit, show roots w t = _ from h w hit]
    · simp only [if_neg hit]
      split
      · exact hp w
      · exact le_rfl
  · rw [add_comm, ← sub_le_iff_le_add]
    apply Real.le_sqrt_of_sq_le
    unfold deficit t at *
    linarith
end ContinualLearning.Prediction
