import ContinualLearning.Prediction
import ContinualLearning.Entropy

namespace ContinualLearning.Prediction
open Real ContinualLearning.Info
open scoped Classical
variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B] [Nonempty A]

/-- Accuracy is measured under the original distribution on histories. -/
noncomputable def accuracy (p : Ω → ℝ) (X guess : Ω → A) :=
  ∑ w, if X w = guess w then p w else 0

/-- No matter which function of Y guesses X, its squared advantage over uniform
is bounded by half the conditional entropy deficit (in nats). -/
theorem conditionalPinsker {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (X : Ω → A) (Y : Ω → B) (guess : B → A) :
    2 * (accuracy p X (guess ∘ Y) - 1 / Fintype.card A)^2 ≤
      log (Fintype.card A) - condH p X Y := by
  let joint := pair X Y
  let q : A × B → ℝ := fun z => mass p Y z.2 / Fintype.card A
  have nc : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have norm : ∑ z, q z = 1 := by
    rw [Fintype.sum_prod_type_right]
    simp only [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [mul_div_cancel₀ _ nc.ne']
    exact (sum_mass p Y).trans ht
  have ac (z : A × B) (hz : 0 < mass p joint z) : 0 < q z := by
    have h : mass p joint z ≤ mass p Y z.2 := by
      rw [← sum_mass_pair p X Y z.2]
      exact Finset.single_le_sum (f := fun a => mass p joint (a, z.2))
        (fun _ _ => mass_nonneg hp _ _) (Finset.mem_univ z.1)
    exact div_pos (hz.trans_le h) nc
  have h := pinsker (mass p joint) q (mass_nonneg hp _)
    (fun z => div_nonneg (mass_nonneg hp _ _) nc.le) ac
    ((sum_mass p joint).trans ht) norm (fun z => z.1 = guess z.2)
  have unif : (∑ z : A × B, if z.1 = guess z.2 then q z else 0) =
      1 / (Fintype.card A : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    simp [q, div_eq_mul_inv, ← Finset.sum_mul, sum_mass, ht]
  have matchEq : (∑ z : A × B, if z.1 = guess z.2 then mass p joint z else 0) =
      accuracy p X (guess ∘ Y) := by
    simpa [accuracy, joint, pair, mul_ite] using
      sum_mass_mul p joint (fun z => if z.1 = guess z.2 then 1 else 0)
  rw [matchEq, unif, sum_mass_mul p joint (fun z => log (mass p joint z) - log (q z))] at h
  apply h.trans
  unfold condH H
  rw [show log (Fintype.card A) = ∑ w, p w * log (Fintype.card A) by
    rw [← Finset.sum_mul, ht, one_mul], ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  rcases (hp w).eq_or_lt with e | e
  · simp [← e]
  · change p w * (log (mass p (pair X Y) (pair X Y w)) -
      log (mass p Y (Y w) / Fintype.card A)) ≤ _
    rw [log_div (mass_pos hp Y e).ne' nc.ne']
    exact le_of_eq (by ring)


section Roots
variable {C L Z G : Type} [Fintype C] [Fintype L] [Fintype G] [One G] {r : ℕ}

def view (aux : Ω → C) (roots : Ω → Fin r → G) (k : ℕ) (w : Ω) :=
  (aux w, fun i : Fin r => if i.val < k then roots w i else 1)

omit [Fintype Ω] [Fintype C] [Fintype G] in
theorem viewEq (aux : Ω → C) (roots : Ω → Fin r → G) (k : ℕ) (u v : Ω) :
    view aux roots k u = view aux roots k v ↔
      aux u = aux v ∧ ∀ i : Fin r, i.val < k → roots u i = roots v i := by
  simp only [view, Prod.mk.injEq, funext_iff]
  constructor
  · exact fun h => ⟨h.1, fun i hi => by simpa [hi] using h.2 i⟩
  · exact fun h => ⟨h.1, fun i => by
      by_cases hi : i.val < k
      · simp [hi, h.2 i hi]
      · simp [hi]⟩

noncomputable def deficit (p : Ω → ℝ) (aux : Ω → C) (roots : Ω → Fin r → G) (j : Fin r) :=
  log (Fintype.card G) - condH p (fun w => roots w j) (view aux roots j.val)

theorem deficit_nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (aux : Ω → C) (roots : Ω → Fin r → G) (j : Fin r) : 0 ≤ deficit p aux roots j :=
  sub_nonneg.mpr ((condH_le_H hp ht _ _).trans (H_card hp ht _))

omit [Fintype C] in
theorem entropyChain {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (aux : Ω → C) (roots : Ω → Fin r → G) :
    ∑ j, deficit p aux roots j =
      r * log (Fintype.card G) - (H p (view aux roots r) - H p aux) := by
  let h := fun k => H p (view aux roots k)
  have zero : h 0 = H p aux := H_equiv hp (fun u v => by simp [viewEq])
  have step (j : Fin r) :
      H p (pair (fun w => roots w j) (view aux roots j.val)) = h (j.val+1) := by
    apply H_equiv hp
    intro u v
    rw [viewEq]
    simp only [pair, Prod.mk.injEq, viewEq]
    constructor
    · rintro ⟨hj, ha, prev⟩
      refine ⟨ha, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|e
      · exact prev i l
      · exact (Fin.ext e : i = j) ▸ hj
    · rintro ⟨ha, up⟩
      exact ⟨up j (by omega), ha, fun i hi => up i (by omega)⟩
  have cond (j : Fin r) : deficit p aux roots j =
      log (Fintype.card G) - (h (j.val + 1) - h j.val) := by
    unfold deficit condH
    rw [step]
  simp_rw [cond]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun j => h (j+1) - h j) r,
    Finset.sum_range_sub, zero]

theorem totalDeficit {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (s : Ω → C) (obs : Ω → L) (roots : Ω → Fin r → G) (z : Ω → Z) (n : ℕ)
    (decode : ∀ u v, s u = s v → obs u = obs v → roots u = roots v → z u = z v)
    (budget : Real.log (Fintype.card L) ≤ (n:ℝ)*log (Fintype.card G) - r*log (Fintype.card G)) :
    (∑ j, deficit p (pair obs s) roots j) ≤ n * log (Fintype.card G) - condH p z s := by
  rw [entropyChain hp]
  have recover : H p (pair z s) ≤ H p (view (pair obs s) roots r) := by
    apply H_mono hp
    intro u v eq
    obtain ⟨h, h'⟩ := (viewEq _ _ _ _ _).mp eq
    have hs : s u = s v := congrArg Prod.snd h
    exact Prod.ext (decode u v hs (congrArg Prod.fst h)
      (funext fun i => h' i i.isLt)) hs
  have limit := (condH_le_H hp ht obs s).trans ((H_card hp ht obs).trans budget)
  unfold condH at *
  linarith
end Roots
end ContinualLearning.Prediction
