import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite information in nats. All probabilities are real-valued, including on null events. -/
namespace ContinualLearning.Info
open scoped Classical
noncomputable section

variable {Ω A B C : Type} [Fintype Ω]

def mass (p : Ω → ℝ) (X : Ω → A) (a : A) : ℝ :=
  ∑ w, if X w = a then p w else 0

def pair (X : Ω → A) (Y : Ω → B) : Ω → A × B := fun w => (X w, Y w)

def H (p : Ω → ℝ) (X : Ω → A) : ℝ :=
  ∑ w, p w * (-Real.log (mass p X (X w)))

def condH (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) : ℝ :=
  H p (pair X Y) - H p Y

theorem mass_nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (X : Ω → A) (a : A) :
    0 ≤ mass p X a := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact hp w
  · exact le_rfl

theorem mass_pos {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (X : Ω → A)
    {w : Ω} (hw : 0 < p w) : 0 < mass p X (X w) := by
  apply Finset.sum_pos' _ ⟨w, Finset.mem_univ w, by simp [hw]⟩
  intro v _
  split
  · exact hp v
  · exact le_rfl

theorem sum_mass_mul [Fintype A] (p : Ω → ℝ) (X : Ω → A) (f : A → ℝ) :
    ∑ a, mass p X a * f a = ∑ w, p w * f (X w) := by
  unfold mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem sum_mass [Fintype A] (p : Ω → ℝ) (X : Ω → A) :
    ∑ a, mass p X a = ∑ w, p w := by
  simpa using sum_mass_mul p X (fun _ => 1)

theorem sum_mass_pair [Fintype A] (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (b : B) :
    ∑ a, mass p (pair X Y) (a,b) = mass p Y b := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : Y w = b <;> simp [pair,e]

theorem H_mass [Fintype A] (p : Ω → ℝ) (X : Ω → A) :
    H p X = ∑ a, mass p X a * (-Real.log (mass p X a)) :=
  (sum_mass_mul p X (fun a => -Real.log (mass p X a))).symm

theorem mass_mono {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) {X : Ω → A} {Y : Ω → B}
    (f : ∀ u v, X u = X v → Y u = Y v) (w : Ω) :
    mass p X (X w) ≤ mass p Y (Y w) := by
  apply Finset.sum_le_sum
  intro u _
  by_cases h : X u = X w
  · simp [h, f u w h]
  · simp only [if_neg h]
    split
    · exact hp u
    · exact le_rfl

theorem H_mono {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) {X : Ω → A} {Y : Ω → B}
    (f : ∀ u v, X u = X v → Y u = Y v) : H p Y ≤ H p X := by
  apply Finset.sum_le_sum
  intro w _
  rcases eq_or_lt_of_le (hp w) with hw | hw
  · simp [← hw]
  · exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log (mass_pos hp X hw) (mass_mono hp f w))) (hp w)

theorem H_equiv {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) {X : Ω → A} {Y : Ω → B}
    (f : ∀ u v, X u = X v ↔ Y u = Y v) : H p X = H p Y :=
  le_antisymm (H_mono hp (fun u v => (f u v).mpr)) (H_mono hp (fun u v => (f u v).mp))

theorem H_swap {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (X : Ω → A) (Y : Ω → B) :
    H p (pair X Y) = H p (pair Y X) :=
  H_equiv hp (by intro u v; simp [pair, and_comm])

theorem condH_nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (X : Ω → A) (Y : Ω → B) :
    0 ≤ condH p X Y :=
  sub_nonneg.mpr (H_mono hp (fun _ _ e => congrArg Prod.snd e))

theorem H_independent {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (X : Ω → A) (Y : Ω → B)
    (ind : ∀ a b, mass p (pair X Y) (a,b) = mass p X a * mass p Y b) :
    H p (pair X Y) = H p X + H p Y := by
  unfold H
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rcases eq_or_lt_of_le (hp w) with hw | hw
  · simp [← hw]
  · change p w * -Real.log (mass p (pair X Y) (X w, Y w)) = _
    rw [ind, Real.log_mul (mass_pos hp X hw).ne' (mass_pos hp Y hw).ne']
    ring

/-- Tangent-line inequality for KL, including points of zero mass. -/
theorem log_point_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pos : 0 < u → 0 < v) :
    u * -Real.log u ≤ u * -Real.log v + (v - u) := by
  rcases eq_or_lt_of_le hu with e | h
  · subst u; simpa
  have h' := Real.log_le_sub_one_of_pos (div_pos (pos h) h)
  rw [Real.log_div (pos h).ne' h.ne'] at h'
  have := mul_le_mul_of_nonneg_left h' hu
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at this
  linarith

/-- A sub-probability code upper-bounds entropy. No normalized-prior assumption needed. -/
theorem H_cross [Fintype A] {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (X : Ω → A) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (pos : ∀ w, 0 < p w → 0 < q (X w))
    (budget : ∑ a, q a ≤ ∑ w, p w) :
    H p X ≤ ∑ w, p w * -Real.log (q (X w)) := by
  rw [H_mass, ← sum_mass_mul p X (fun a => -Real.log (q a))]
  have supp (a : A) (ha : 0 < mass p X a) : 0 < q a := by
    by_contra h
    refine ha.not_ge (Finset.sum_nonpos ?_)
    intro w _
    split
    · rename_i e
      exact le_of_not_gt (fun hw => h (e ▸ pos w hw))
    · exact le_rfl
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => log_point_bound (mass_nonneg hp X a) (hq a) (supp a))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_mass] at h
  linarith

theorem H_card [Fintype A] {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (X : Ω → A) : H p X ≤ Real.log (Fintype.card A) := by
  have nonempty : Nonempty A := by
    by_contra! e
    have := sum_mass p X
    simp [ht] at this
  have hpA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h := H_cross hp X (fun _ => (Fintype.card A : ℝ)⁻¹)
    (fun _ => (inv_pos.mpr hpA).le) (fun _ _ => inv_pos.mpr hpA)
    (by simp [ht, hpA.ne'])
  simpa [← Finset.sum_mul, ht] using h

/-- Conditional code lengths with optional unused mass on null contexts. -/
theorem condH_cross [Fintype A] [Fintype B] {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (X : Ω → A) (Y : Ω → B) (q : A → B → ℝ)
    (hq : ∀ a b, 0 ≤ q a b)
    (pos : ∀ w, 0 < p w → 0 < q (X w) (Y w))
    (budget : ∀ b, ∑ a, q a b ≤ 1) :
    condH p X Y ≤ ∑ w, p w * -Real.log (q (X w) (Y w)) := by
  let joint := fun ab : A × B => q ab.1 ab.2 * mass p Y ab.2
  have hb : ∑ ab, joint ab ≤ ∑ w, p w := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_mass p Y]
    apply Finset.sum_le_sum
    intro b _
    simpa [joint, ← Finset.sum_mul] using
      mul_le_mul_of_nonneg_right (budget b) (mass_nonneg hp Y b)
  have h := H_cross hp (pair X Y) joint
    (fun ab => mul_nonneg (hq ab.1 ab.2) (mass_nonneg hp Y ab.2))
    (fun w hw => mul_pos (pos w hw) (mass_pos hp Y hw)) hb
  refine sub_le_iff_le_add.mpr (h.trans ?_)
  unfold H
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rcases eq_or_lt_of_le (hp w) with hw | hw
  · simp [← hw]
  · simp only [joint, pair, Real.log_mul (pos w hw).ne' (mass_pos hp Y hw).ne']
    linarith

def kernel (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (a : A) (b : B) : ℝ :=
  mass p (pair X Y) (a,b) / mass p Y b

theorem kernel_nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (X : Ω → A) (Y : Ω → B) (a : A) (b : B) :
    0 ≤ kernel p X Y a b :=
  div_nonneg (mass_nonneg hp (pair X Y) _) (mass_nonneg hp Y _)

theorem kernel_pos {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (X : Ω → A) (Y : Ω → B) {w : Ω} (hw : 0 < p w) :
    0 < kernel p X Y (X w) (Y w) :=
  div_pos (mass_pos hp (pair X Y) hw) (mass_pos hp Y hw)

theorem kernel_sum [Fintype A] (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (b : B) :
    ∑ a, kernel p X Y a b ≤ 1 := by
  simp only [kernel, div_eq_mul_inv, ← Finset.sum_mul, sum_mass_pair]
  by_cases h : mass p Y b = 0 <;> simp [h]

theorem condH_kernel {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (X : Ω → A) (Y : Ω → B) :
    condH p X Y = ∑ w, p w * -Real.log (kernel p X Y (X w) (Y w)) := by
  unfold condH H
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rcases eq_or_lt_of_le (hp w) with hw | hw
  · simp [← hw]
  · change _ = p w * -Real.log (mass p (pair X Y) ((pair X Y) w) / mass p Y (Y w))
    rw [Real.log_div (mass_pos hp (pair X Y) hw).ne' (mass_pos hp Y hw).ne']
    ring

theorem condH_le_H [Fintype A] [Fintype B] {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (ht : ∑ w, p w = 1) (X : Ω → A) (Y : Ω → B) :
    condH p X Y ≤ H p X :=
  condH_cross hp X Y (fun a _ => mass p X a) (fun a _ => mass_nonneg hp X a)
    (fun _ hw => mass_pos hp X hw) (fun _ => (sum_mass p X).trans ht |>.le)

theorem conditioning_reduces [Fintype A] [Fintype B] [Fintype C] {p : Ω → ℝ}
    (hp : ∀ w, 0 ≤ p w) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    condH p X (pair Y Z) ≤ condH p X Y := by
  rw [condH_kernel hp X Y]
  exact condH_cross hp X (pair Y Z) (fun a b => kernel p X Y a b.1)
    (fun _ _ => kernel_nonneg hp X Y _ _) (fun _ hw => kernel_pos hp X Y hw)
    (fun _ => kernel_sum p X Y _)

theorem condH_chain {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    condH p (pair X Y) Z = condH p Y Z + condH p X (pair Y Z) := by
  have h : H p (pair (pair X Y) Z) = H p (pair X (pair Y Z)) :=
    H_equiv hp (by intro u v; simp [pair, and_assoc])
  unfold condH
  rw [h]
  ring

end
end ContinualLearning.Info
