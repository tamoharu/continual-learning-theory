import ContinualLearning.Entropy
import Mathlib.Tactic.Group

/-! Relating the original independent vertex labels to the repeated-colour model.
No commutativity assumption on the label group. -/
namespace ContinualLearning.Info
open scoped Classical
noncomputable section
variable {V G Ω C S : Type} [Group G]

/-- For any fixed latent labels, independent uniform vertex labels remain uniform. -/
def gaugeEquiv (Z : V → G) : Equiv.Perm (V → G) where
  toFun P i := P i * (Z i)⁻¹
  invFun H i := H i * Z i
  left_inv P := by funext i; simp
  right_inv H := by funext i; simp

theorem gauge_old (Z P : V → G) (i j : V) (e : Z i = Z j) :
    gaugeEquiv Z P i * (gaugeEquiv Z P j)⁻¹ = P i * (P j)⁻¹ := by
  change P i * (Z i)⁻¹ * (P j * (Z j)⁻¹)⁻¹ = _
  rw [e]
  group

theorem gauge_new (Z P : V → G) (i j : V) :
    (P i)⁻¹ * (gaugeEquiv Z P i * (gaugeEquiv Z P j)⁻¹) * P j = (Z i)⁻¹ * Z j := by
  change (P i)⁻¹ * (P i * (Z i)⁻¹ * (P j * (Z j)⁻¹)⁻¹) * P j = _
  group

/-- Identity for arbitrary finite latent randomness C. Only the vertex labels are
changed by the gauge transformation. In particular, this applies to dependent scores. -/
theorem gauge_average [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype G]
    [Fintype C] [Nonempty C] (p : Ω → ℝ) (Z : Ω × C → V → G)
    (F : Ω → (V → G) → ℝ) :
    (∑ w : Ω × (V → G), p w.1 / (Fintype.card (V → G) : ℝ) * F w.1 w.2) =
    (∑ P : V → G, ∑ w : Ω × C, p w.1 / (Fintype.card C : ℝ) *
      F w.1 (gaugeEquiv (Z w) P)) / (Fintype.card (V → G) : ℝ) := by
  have cpos : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_comm (s := Finset.univ (α := V → G))]
  simp_rw [← Finset.mul_sum, Equiv.sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    div_eq_mul_inv]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  field_simp

theorem gauge_bound [Fintype Ω] [Fintype G] {n m : ℕ} (p : Ω → ℝ)
    (idx : Ω → Fin n → Fin n) (column : Fin m) (enc : Ω → (Fin n → G) → S)
    (blind : ∀ w H P, (∀ i j, idx w i = idx w j → H i * (H j)⁻¹ = P i * (P j)⁻¹) →
      enc w H = enc w P)
    (pay : S → (Fin n → Fin n → G) → ℝ) (B : ℝ)
    (per : ∀ P, (∑ w : Ω × (Fin n → Fin m → G),
      p w.1 / (Fintype.card (Fin n → Fin m → G) : ℝ) *
        pay (enc w.1 P) (fun i j =>
          P i * ((w.2 (idx w.1 i) column)⁻¹ * w.2 (idx w.1 j) column) * (P j)⁻¹)) ≤ B) :
    (∑ w : Ω × (Fin n → G), p w.1 / (Fintype.card (Fin n → G) : ℝ) *
      pay (enc w.1 w.2) (fun i j => w.2 i * (w.2 j)⁻¹)) ≤ B := by
  let Z := fun w : Ω × (Fin n → Fin m → G) => fun i => w.2 (idx w.1 i) column
  let F := fun w H => pay (enc w H) (fun i j => H i * (H j)⁻¹)
  rw [gauge_average p Z F]
  refine (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr ?_
  have s : B * (Fintype.card (Fin n → G) : ℝ) = ∑ _ : Fin n → G, B := by
    simp [mul_comm]
  rw [s]
  apply Finset.sum_le_sum
  intro P _
  refine le_trans ?_ (per P)
  apply Finset.sum_le_sum
  intro w _
  have eq : enc w.1 (gaugeEquiv (Z w) P) = enc w.1 P := by
    apply blind
    intro i j h
    exact gauge_old _ _ _ _ (by simp [Z,h])
  have changeLabel (i j : Fin n) :
      gaugeEquiv (Z w) P i * (gaugeEquiv (Z w) P j)⁻¹ =
        P i * ((Z w i)⁻¹ * Z w j) * (P j)⁻¹ := by
    rw [← gauge_new (Z w) P i j]
    group
  simp only [F, eq, changeLabel]
  exact le_rfl

end
end ContinualLearning.Info
