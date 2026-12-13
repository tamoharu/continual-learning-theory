import ContinualLearning.Entropy

/-! The saved-state charge appears once, even though the latent labels are redrawn. -/
namespace ContinualLearning.Info
open scoped Classical
noncomputable section

variable {Ω A B C P S : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [Fintype S] {p : Ω → ℝ}

-- Conditional subadditivity follows by assigning a product of the single-coordinate codes.
theorem condH_vector {I : Type} [Fintype I] (hp : ∀ w, 0 ≤ p w)
    (W : Ω → I → A) (Y : Ω → B) :
    condH p W Y ≤ ∑ i, condH p (fun w => W w i) Y := by
  let q := fun i => kernel p (fun w => W w i) Y
  let code := fun f : I → A => fun b => ∏ i, q i (f i) b
  have nonneg (f : I → A) (b : B) : 0 ≤ code f b :=
    Finset.prod_nonneg (fun _ _ => kernel_nonneg hp _ _ _ _)
  have pos (w : Ω) (hw : 0 < p w) : 0 < code (W w) (Y w) :=
    Finset.prod_pos (fun i _ => kernel_pos hp (fun u => W u i) Y hw)
  have sum (b : B) : ∑ f, code f b ≤ 1 := by
    unfold code
    rw [← Fintype.prod_sum (fun i a => q i a b)]
    exact Finset.prod_le_one
      (fun _ _ => Finset.sum_nonneg (fun _ _ => kernel_nonneg hp _ _ _ _))
      (fun _ _ => kernel_sum _ _ _ _)
  refine (condH_cross hp W Y code nonneg pos sum).trans ?_
  simp_rw [condH_kernel hp]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  apply Finset.sum_le_sum
  intro w _
  rcases eq_or_lt_of_le (hp w) with hw | hw
  · simp [← hw]
  · unfold code
    rw [Real.log_prod (fun i _ => (kernel_pos hp (fun u => W u i) Y hw).ne'),
      ← Finset.sum_neg_distrib, Finset.mul_sum]

-- The side information is statistically independent of W, while S can be any function.
omit [Fintype A] in
theorem saved_once (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (W : Ω → A)
    (labels : Ω → P) (state : Ω → S)
    (ind : ∀ x y, mass p (pair W labels) (x,y) = mass p W x * mass p labels y)
    (q : ℕ) (budget : Fintype.card S ≤ 2^q) :
    H p W ≤ condH p W (pair labels state) + (q:ℝ) * Real.log 2 := by
  have room : H p state ≤ (q:ℝ) * Real.log 2 := by
    have ne : Nonempty S := by
      by_contra! e
      have := sum_mass p state
      simp [ht] at this
    apply (H_card hp ht state).trans
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast budget)
  have discard : H p (pair W labels) ≤ H p (pair W (pair labels state)) :=
    H_mono hp (by intro u v; simp [pair]; tauto)
  rw [H_independent hp W labels ind] at discard
  have sub := condH_le_H hp ht state labels
  unfold condH at *
  rw [H_swap hp state labels] at sub
  linarith

theorem columns_bound {n m : ℕ} (hp : ∀ w, 0 ≤ p w)
    (W : Ω → Fin n → Fin m → A) (labels : Ω → P) (state : Ω → S) (Z : Ω → Fin n → A)
    (copies : ∀ i x, mass p (pair (fun w j => W w j i) (pair labels state)) x =
      mass p (pair Z (pair labels state)) x)
    : condH p W (pair labels state) ≤ (m:ℝ) * condH p Z (pair labels state) := by
  let T := fun w i j => W w j i
  let Y := pair labels state
  have eq : condH p W Y = condH p T Y := by
    unfold condH
    congr 1
    apply H_equiv hp
    intro u v
    simp only [pair, Prod.mk.injEq, T]
    exact and_congr ⟨fun h => by rw [h], fun e => funext fun j => funext fun i =>
      congrFun (congrFun e i) j⟩ Iff.rfl
  have same (i : Fin m) : condH p (fun w => T w i) Y = condH p Z Y := by
    unfold condH
    congr 1
    rw [H_mass, H_mass]
    apply Finset.sum_congr rfl
    intro x _
    change mass p (pair (fun w j => W w j i) (pair labels state)) x *
      -Real.log (mass p (pair (fun w j => W w j i) (pair labels state)) x) = _
    rw [copies]
  have h := condH_vector hp T Y
  simp_rw [same] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact eq.le.trans h

theorem amplifier {n m : ℕ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (W : Ω → Fin n → Fin m → A) (labels : Ω → P) (state : Ω → S) (Z : Ω → Fin n → A)
    (ind : ∀ x y, mass p (pair W labels) (x,y) = mass p W x * mass p labels y)
    (copies : ∀ i x, mass p (pair (fun w j => W w j i) (pair labels state)) x =
      mass p (pair Z (pair labels state)) x)
    (q : ℕ) (budget : Fintype.card S ≤ 2^q) (L : ℝ) :
    (m:ℝ) * (L - condH p Z (pair labels state)) ≤
      ((m:ℝ) * L - H p W) + (q:ℝ)*Real.log 2 := by
  have cost := saved_once hp ht W labels state ind q budget
  linarith [columns_bound hp W labels state Z copies]

/-- Conditional mutual information in nats. -/
def condI (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :=
  condH p Y Z - condH p Y (pair Z X)

/-- On every positive-mass outcome, an additional observation does not
change the conditional distribution of S given Y. -/
def condIndep (p : Ω → ℝ) (state : Ω → S) (X : Ω → A) (Y : Ω → B) :=
  ∀ w, 0 < p w → ∀ s, kernel p state (pair Y X) s (Y w,X w) = kernel p state Y s (Y w)

omit [Fintype S] [Fintype A] [Fintype B] in
theorem deterministic_indep (hp : ∀ w, 0 ≤ p w) (state : Ω → S)
    (X : Ω → A) (Y : Ω → B) (depends : ∀ u v, Y u = Y v → state u = state v) :
    condIndep p state X Y := by
  intro w hw s
  have law {D : Type} (Z : Ω → D) (det : ∀ u v, Z u = Z v → state u = state v) :
      kernel p state Z s (Z w) = if state w = s then 1 else 0 := by
    have joint : mass p (pair state Z) (s,Z w) =
        if state w = s then mass p Z (Z w) else 0 := by
      unfold mass
      by_cases a : state w = s
      · rw [if_pos a]
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : Z u = Z w
        · simp [pair,h,det u w h,a]
        · simp [pair,h]
      · rw [if_neg a]
        apply Finset.sum_eq_zero
        intro u _
        by_cases h : Z u = Z w
        · simp [pair,h,det u w h,a]
        · simp [pair,h]
    unfold kernel
    rw [joint]
    split <;> simp [(mass_pos hp Z hw).ne']
  exact (law (pair Y X) (fun u v e => depends u v (congrArg Prod.fst e))).trans
    (law Y depends).symm

theorem dataProcessing (hp : ∀ w, 0 ≤ p w) (state : Ω → S)
    (W : Ω → A) (old : Ω → B) (labels : Ω → P)
    (markov : condIndep p state W (pair labels old)) :
    condI p W state labels ≤ condI p old state labels := by
  have cond : condH p state (pair (pair labels old) W) = condH p state (pair labels old) := by
    rw [condH_kernel hp, condH_kernel hp]
    apply Finset.sum_congr rfl
    intro w _
    rcases (hp w).eq_or_lt with h | h
    · simp [← h]
    exact congrArg (fun q => p w * -Real.log q) (markov w h (state w))
  have reorder : condH p state (pair (pair labels old) W) =
      condH p state (pair (pair labels W) old) := by
    unfold condH
    congr 1 <;> apply H_equiv hp <;> intro u v <;> simp [pair] <;> tauto
  unfold condI
  apply sub_le_sub_left
  rw [← cond, reorder]
  exact conditioning_reduces hp _ _ _

omit [Fintype A] [Fintype P] [Fintype S] in
theorem saved_info (hp : ∀ w, 0 ≤ p w) (W : Ω → A) (labels : Ω → P) (state : Ω → S)
    (ind : ∀ x y, mass p (pair W labels) (x,y) = mass p W x * mass p labels y) :
    H p W = condH p W (pair labels state) + condI p W state labels := by
  have eq : H p (pair W (pair labels state)) = H p (pair state (pair labels W)) :=
    H_equiv hp (by intro u v; simp [pair]; tauto)
  unfold condI condH
  rw [eq, H_swap hp labels state, H_swap hp labels W, H_independent hp W labels ind]
  ring

theorem amplifier_info {n m : ℕ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (W : Ω → Fin n → Fin m → A) (labels : Ω → P) (state : Ω → S) (Z : Ω → Fin n → A)
    (ind : ∀ x y, mass p (pair W labels) (x,y) = mass p W x * mass p labels y)
    (old : Ω → B) (markov : condIndep p state W (pair labels old))
    (copies : ∀ i x, mass p (pair (fun w j => W w j i) (pair labels state)) x =
      mass p (pair Z (pair labels state)) x)
    (q : ℕ) (budget : Fintype.card S ≤ 2^q) (L : ℝ) :
    (m:ℝ) * (L - condH p Z (pair labels state)) ≤
      ((m:ℝ) * L - H p W) + min ((q:ℝ)*Real.log 2) (condI p old state labels) := by
  rw [add_min]
  apply le_min (amplifier hp ht W labels state Z ind copies q budget L)
  linarith [columns_bound hp W labels state Z copies, saved_info hp W labels state ind,
    dataProcessing hp state W old labels markov]

end
end ContinualLearning.Info
