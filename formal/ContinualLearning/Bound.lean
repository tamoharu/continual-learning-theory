import ContinualLearning.Task
import ContinualLearning.Names
import ContinualLearning.Gauge
import ContinualLearning.Partition
import ContinualLearning.PredictionCode
import ContinualLearning.RandomGraphPairs
import ContinualLearning.RandomGraphRate

/-! The finite-sample bound on arbitrary codes. No component sizes, entropy
bounds, independence of replicas or decoder witnesses are assumed. -/
namespace ContinualLearning.ER
open Info Prediction Real Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {Ω G S : Type} [Fintype Ω]

theorem commutePairs (p : Ω → ℝ) (f : Fin n → Fin n → Ω → ℝ) :
    (∑ w, p w * pairMean (fun i j => f i j w)) =
      pairMean (fun i j => ∑ w, p w * f i j w) := by
  unfold pairMean
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 2
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

def big (K : ℕ) (B : Net n) : ℝ :=
  pairMean fun i j => if K < size B.Reachable i ∧ K < size B.Reachable j then 1 else 0

theorem bigMean {B : Ω → Net n} {ν : Ω → ℝ} {b : ℝ} (hn : 1 < n)
    (law : Law B ν b) (K : ℕ) : avg B ν (big K) = pairTail n b K := by
  unfold avg big
  rw [commutePairs ν (fun i j w => if K < size (B w).Reachable i ∧
    K < size (B w).Reachable j then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero, pairMean, Fintype.card_fin]
  rw [← Finset.sum_sub_distrib]
  have h := fun i => pair_avg_eq law K i hn
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at h
  simp_rw [h]
  have pos : (1:ℝ) < n := by exact_mod_cast hn
  have p0 : (0:ℝ) < n := by linarith
  have p1 : (0:ℝ) < n-1 := by linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def rename (A : Ω → Net n) (u : Ω × Equiv.Perm (Fin n)) : Net n :=
  SimpleGraph.comap u.2 (A u.1)
def idxOf (A : Ω → Net n) (u : Ω × Equiv.Perm (Fin n)) :=
  representative (A u.1) ∘ u.2

omit [Fintype Ω] in
theorem sameId (A : Ω → Net n) (u : Ω × Equiv.Perm (Fin n)) :
    rel (idxOf A) u = (rename A u).Reachable := by
  funext i j
  apply propext
  exact (rootEq _ _ _).trans
    (SimpleGraph.Iso.reachable_iff (φ := SimpleGraph.Iso.comap u.2 (A u.1)))

theorem entropyLimit [Group G] [Fintype G] [Fintype S] {q : ℕ} {a : ℝ}
    {A : Ω → Net n} {μ : Ω → ℝ} (law : Law A μ (a/((n:ℝ)-1)))
    (hn : 1 < n) (hg : 2 ≤ Fintype.card G)
    (s : Ω × Equiv.Perm (Fin n) → S) (budget : Fintype.card S ≤ 2^q)
    (L : ℕ) (c : Fin (Nat.log (Fintype.card G) n + 1)) :
    let p := extend μ (Equiv.Perm (Fin n))
    let g := Fintype.card G
    let m := Nat.log g n + 1
    let ν := extend p (Fin n → Fin m → G)
    n * log (g:ℝ) - condH ν (col (idxOf A) c) (side s) ≤ cost n g q L a := by
  intro p g m ν
  have hk : n ≤ g ^ m := (Nat.lt_pow_succ_log_self (show 1 < g from hg) n).le
  have sym : Symmetric p (idxOf A) := symmetrize μ (fun w => representative (A w))
  have h := drawBound (by omega) (ext_nn law.nonnegative) (ext_sum law.total) sym s c q budget hk L
  have ov : overflow p (rel (idxOf A)) L = n * tail n (a/((n:ℝ)-1)) L := by
    have rp : Law (rename A) p (a/((n:ℝ)-1)) := by
      refine ⟨ext_nn law.nonnegative, ext_sum law.total, ?_⟩
      intro i j ne f fresh
      rw [show avg (rename A) p _ = _ from permAverage law _, show avg (rename A) p f = _
        from permAverage law f]
      exact law.independent i j ne f fresh
    rw [show rel (idxOf A) = fun w => (rename A w).Reachable from funext (sameId A)]
    exact overflow_eq rp L
  have lg : (m:ℝ) * log (g:ℝ) ≤ log (n:ℝ) + log (g:ℝ) := by
    have gp : 0 < g := by unfold g; omega
    have np : 0 < n := by omega
    have le := Nat.pow_log_le_self g np.ne'
    have bound := Real.log_le_log (show (0:ℝ) < (g:ℝ) ^ Nat.log g n by positivity)
      (show (g:ℝ) ^ Nat.log g n ≤ n by exact_mod_cast le)
    rw [Real.log_pow] at bound
    unfold m
    push_cast
    linarith
  change (m:ℝ) * (n * log (g:ℝ) - condH ν (col (idxOf A) c) (side s)) ≤
    n * ((m:ℝ)*log (g:ℝ) - log n + L + 2) + overflow p (rel (idxOf A)) L * log n +
      q * log 2 at h
  rw [ov] at h
  unfold cost
  apply (le_div_iff₀ (by positivity)).mpr
  have me : (Nat.log g n : ℝ) + 1 = m := by simp [m]
  rw [me]
  linarith [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg n)]

theorem testEq [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n)
    (A B : Net n) : test enc dec A B =
      ∑ h : Fin n → G, (1 / (Fintype.card (Fin n → G):ℝ)) *
        rewardOf B dec (enc (transcript A h)) (fun i j => h i * (h j)⁻¹) := by
  unfold rewardOf
  change test enc dec A B = ∑ h : Fin n → G, 1 / (Fintype.card (Fin n → G):ℝ) *
    pairMean (fun i j => if h i * (h j)⁻¹ = dec (enc (transcript A h)) (transcript B h) i j then 1 else 0)

  rw [commutePairs (fun _ : Fin n → G => 1 / (Fintype.card (Fin n → G):ℝ)) (fun i j h => if h i * (h j)⁻¹ =
    dec (enc (transcript A h)) (transcript B h) i j then 1 else 0)]
  simp only [test, mul_ite, mul_one, mul_zero]
  rfl

theorem shifted [Group G] (x y u v : G) : x * u * y⁻¹ = v ↔ u = x⁻¹ * v * y := by
  constructor
  · rintro rfl
    simp [mul_assoc]
  · rintro rfl
    simp [mul_assoc]

variable [Group G] [Fintype G] [Fintype S] {q L K : ℕ} {a b : ℝ}
  {A : Ω → Net n} {μ : Ω → ℝ}

theorem oneFutureOf {m : ℕ} {D : ℝ} (law : Law A μ a)
    (hn : 1 < n) (c : Fin m)
    (entire : ∀ s : Ω × Equiv.Perm (Fin n) → S,
      n * log (Fintype.card G : ℝ) - condH (extend (extend μ (Equiv.Perm (Fin n)))
        (Fin n → Fin m → G)) (col (idxOf A) c) (side s) ≤ D)
    (enc : Write S G n) (dec : Read S G n) (B : Net n) (hK : 1 ≤ K) :
    let g := Fintype.card G
    avg A μ (fun g' => test enc dec g' B) ≤ level g (big K B)
      + (1-1/(g:ℝ))*((K-1:ℝ)/((n:ℝ)-1)) + √((K:ℝ) * D / ((n:ℝ)-1)) := by
  intro g
  let U := Ω × Equiv.Perm (Fin n)
  let p := extend μ (Equiv.Perm (Fin n))
  let E (u : U) (h : Fin n → G) := enc (transcript (rename A u) h)
  have old : ∀ u H P, (∀ i j, idxOf A u i = idxOf A u j → H i * (H j)⁻¹ = P i * (P j)⁻¹) →
      E u H = E u P := by
    intro u H P eq
    apply congrArg enc
    refine Prod.ext rfl ?_
    funext i j
    by_cases adj : (rename A u).Adj i j
    · have same : rel (idxOf A) u i j := by rw [sameId]; exact adj.reachable
      simp [transcript,adj,eq i j same]
    · simp [transcript,adj]
  have red : avg A μ (fun g' => test enc dec g' B) =
      ∑ w : U × (Fin n → G), p w.1 / (Fintype.card (Fin n → G) : ℝ) *
        rewardOf B dec (E w.1 w.2) (fun i j => w.2 i * (w.2 j)⁻¹) := by
    rw [← permAverage law, Fintype.sum_prod_type]
    unfold avg
    simp only [testEq, Finset.mul_sum, ← mul_assoc, mul_one_div]
    rfl
  rw [red]
  apply gauge_bound p (idxOf A) c E old (rewardOf B dec)
  intro P
  let W := U × (Fin n → Fin m → G)
  let ν := extend p (Fin n → Fin m → G)
  let Z : W → Fin n → G := col (idxOf A) c
  let s (u : U) := E u P
  let f (w : W) (i j : Fin n) := P i * ((Z w i)⁻¹ * Z w j) * (P j)⁻¹
  let d (i j : Fin n) (w : W) := dec (s w.1) (mask B (f w)) i j
  let guess (i j : Fin n) (w : W) := (P i)⁻¹ * d i j w * P j
  have blind : ∀ i j u v, side s u = side s v →
      (∀ x y, B.Reachable x y → (Z u x)⁻¹ * Z u y = (Z v x)⁻¹ * Z v y) →
      guess i j u = guess i j v := by
    intro i j u v eq hz
    have eq' : s u.1 = s v.1 := eq
    have tab : mask B (f u) = mask B (f v) := by
      refine Prod.ext rfl ?_
      funext x y
      by_cases adj : B.Adj x y
      · simp [mask,adj,f,hz x y adj.reachable]
      · simp [mask,adj]
    simp only [guess,d,tab,eq']
  have prob : ∀ w, 0 ≤ ν w := ext_nn (ext_nn law.nonnegative)
  have unit : ∑ w, ν w = 1 := ext_sum (ext_sum law.total)
  have part := partitionBound prob unit B.Reachable
    ⟨fun _ => .rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (side s) Z guess blind hn hK
  have ent := entire s
  change (∑ w : W, ν w * pairMean (fun i j => if f w i j = d i j w then 1 else 0)) ≤ _
  rw [commutePairs ν (fun i j w => if f w i j = d i j w then 1 else 0)]
  refine le_trans ?_ (part.trans ?_)
  · simp only [accuracy, f, shifted, guess, mul_ite, mul_one, mul_zero]
    exact le_rfl
  · apply add_le_add_right
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ent (Nat.cast_nonneg K))
      (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega)))


variable {Ξ : Type} [Fintype Ξ] {B : Ξ → Net n} {ν : Ξ → ℝ}

theorem finiteOf {m : ℕ} {D : ℝ} (first : Law A μ a) (second : Law B ν b)
    (hn : 1 < n) (c : Fin m)
    (entire : ∀ s : Ω × Equiv.Perm (Fin n) → S,
      n * log (Fintype.card G : ℝ) - condH (extend (extend μ (Equiv.Perm (Fin n)))
        (Fin n → Fin m → G)) (col (idxOf A) c) (side s) ≤ D)
    (enc : Write S G n) (dec : Read S G n) (K : ℕ) (hK : 1 ≤ K) :
    let g := Fintype.card G
    success A μ B ν enc dec ≤ level g (pairTail n b K)
      + (1-1/(g:ℝ))*((K-1:ℝ)/((n:ℝ)-1)) + √((K:ℝ) * D / ((n:ℝ)-1)) := by
  intro g
  unfold success avg
  refine le_trans (Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
    (oneFutureOf first hn c entire enc dec (B w) hK) (second.nonnegative w))) ?_
  have eq := bigMean hn second K
  unfold avg at eq
  unfold level
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, second.total, one_mul]
  rw [← eq, Finset.mul_sum]
  apply le_of_eq
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finiteBound (first : Law A μ (a/((n:ℝ)-1))) (second : Law B ν (b/((n:ℝ)-1)))
    (hn : 1 < n) (hg : 2 ≤ Fintype.card G) (budget : Fintype.card S ≤ 2^q)
    (enc : Write S G n) (dec : Read S G n) (L K : ℕ) (hK : 1 ≤ K) :
    success A μ B ν enc dec ≤ ceiling n (Fintype.card G) q L K a b := by
  let c : Fin (Nat.log (Fintype.card G) n + 1) := ⟨0, Nat.succ_pos _⟩
  exact finiteOf first second hn c (fun s => entropyLimit first hn hg s budget L c) enc dec K hK

end
end ContinualLearning.ER
