import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Exploration of a uniform component of an independent-edge graph.
The expectation is evaluated by deferred decisions. After extracting one active
vertex, only the edges from it to as-yet undiscovered vertices are queried.
No edges inside the undiscovered set have been queried.
-/
namespace ContinualLearning.ER
open Filter Topology
noncomputable section

/-- Expectation of a function of the success count of n fresh Bernoulli(p) edges. -/
def draw (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-p) * draw p n f + p * draw p n (fun j => f (j+1))

variable {p : ℝ}

lemma drawMono (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, f i ≤ g i) : draw p n f ≤ draw p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [draw, draw]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih fun i hi => h (i+1) (by omega)) hp.1)

lemma drawConst (n : ℕ) (a : ℝ) : draw p n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [draw, ih]; ring

lemma drawAffine (n : ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    draw p n (fun i => a * f i + b) = a * draw p n f + b := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [draw, ih f, ih (fun j => f (j+1)), draw]
    ring

lemma drawPow (n : ℕ) (y : ℝ) (q : ℕ) :
    draw p n (fun i => y^(q+i)) = y^q * (1-p+p*y)^n := by
  induction n generalizing q with
  | zero => simp [draw]
  | succ n ih =>
    rw [draw, ih]
    have e : (fun j : ℕ => y^(q+(j+1))) = (fun j : ℕ => y^(q+1+j)) := by
      funext j; congr 1; omega
    rw [e, ih, pow_succ y q, pow_succ]
    ring

/-- Coupling when d candidate neighbors are removed. -/
lemma drawDelete (hp : p ∈ Set.Icc (0:ℝ) 1) (n d : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j ≤ n+d, f j ∈ Set.Icc (0:ℝ) 1) :
    draw p n f ≤ draw p (n+d) f + d*p := by
  induction d with
  | zero => simp
  | succ d ih =>
    have low := ih fun j hj => hf j (by omega)
    have a : draw p (n+d) f ≤ 1 := by
      calc
        _ ≤ draw p (n+d) (fun _ => 1) := drawMono hp fun j hj => (hf j (by omega)).2
        _ = _ := drawConst _ _
    have b : 0 ≤ draw p (n+d) (fun j => f (j+1)) := by
      calc
        _ = draw p (n+d) (fun _ => 0) := (drawConst _ _).symm
        _ ≤ _ := drawMono hp fun j hj => (hf (j+1) (by omega)).1
    rw [← Nat.add_assoc, draw, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left a hp.1, mul_nonneg hp.1 b]

/-- Pay f u on queue exhaustion within K extractions, with u vertices still
unseen. Zero payoff if the component is larger. -/
def explore (p : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | _, 0, u => f u
  | 0, _+1, _ => 0
  | k+1, q+1, u => draw p u fun j => explore p f k (q+j) (u-j)

/-- Probability that the component is small (size at most K). -/
def small (p : ℝ) (k q u : ℕ) : ℝ := explore p (fun _ => 1) k q u

lemma smallBounds (hp : p ∈ Set.Icc (0:ℝ) 1) (k q u : ℕ) :
    small p k q u ∈ Set.Icc (0:ℝ) 1 := by
  unfold small
  induction k generalizing q u with
  | zero => cases q <;> simp [explore]
  | succ k ih =>
    cases q with
    | zero => simp [explore]
    | succ q =>
      rw [explore]
      constructor
      · calc
          _ = draw p u (fun _ => 0) := (drawConst _ _).symm
          _ ≤ _ := drawMono hp fun j _ => (ih _ _).1
      · calc
          _ ≤ draw p u (fun _ => 1) := drawMono hp fun j _ => (ih _ _).2
          _ = _ := drawConst _ _

lemma smallDelete (hp : p ∈ Set.Icc (0:ℝ) 1) (k q u d : ℕ) :
    small p k q u ≤ small p k q (u+d) + k*d*p := by
  induction k generalizing q u with
  | zero => cases q <;> simp [small, explore]
  | succ k ih =>
    cases q with
    | zero => simp [small, explore]; have := hp.1; positivity
    | succ q =>
      let f := fun j => small p k (q+j) (u+d-j)
      change draw p u (fun j => small p k (q+j) (u-j)) ≤ draw p (u+d) f + _
      calc
        _ ≤ draw p u (fun j => 1 * f j + (k:ℝ)*d*p) := by
          apply drawMono hp
          intro j hj
          have h := ih (q+j) (u-j)
          simpa [f, show u-j+d = u+d-j by omega] using h
        _ = draw p u f + (k:ℝ)*d*p := by rw [drawAffine, one_mul]
        _ ≤ _ := by
          have h := drawDelete hp u d f fun _ _ => smallBounds hp _ _ _
          push_cast
          linarith

/-- A supercritical extinction test also works at criticality: the factor x
discounts one extraction and makes the potential bound uniform in graph size. -/
lemma smallPotential (hp : p ∈ Set.Icc (0:ℝ) 1) {N : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hstep : y ≤ x * (1-p+p*y)^N) (k q u : ℕ) (hu : u ≤ N) :
    y^q ≤ small p k q u + x^k := by
  have pp : 0 ≤ p := hp.1
  have xp : 0 ≤ x := hx.1
  have yp : 0 ≤ y := hy.1
  have base : 1-p+p*y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg pp yp), by nlinarith [hy.2]⟩
  induction k generalizing q u with
  | zero =>
    rw [pow_zero]
    exact (pow_le_one₀ yp hy.2).trans (le_add_of_nonneg_left (smallBounds hp _ _ _).1)
  | succ k ih =>
    cases q with
    | zero =>
      simp only [pow_zero, small, explore, le_add_iff_nonneg_right]
      positivity
    | succ q =>
      let f := fun j => small p k (q+j) (u-j)
      have h : draw p u (fun j => y^(q+j)) ≤ draw p u (fun j => 1 * f j + x^k) := by
        apply drawMono hp
        intro j _
        simpa [f] using ih (q+j) (u-j) (by omega)
      rw [drawPow, drawAffine, one_mul] at h
      have bound := pow_le_pow_of_le_one base.1 base.2 hu
      have rewrite : small p (k+1) (q+1) u = draw p u f := rfl
      rw [rewrite, pow_succ, pow_succ]
      calc
        _ ≤ y^q * (x * (1-p+p*y)^u) := mul_le_mul_of_nonneg_left
          (hstep.trans (mul_le_mul_of_nonneg_left bound xp)) (by positivity)
        _ = x * (y^q * (1-p+p*y)^u) := by ring
        _ ≤ x * (draw p u f + x^k) := mul_le_mul_of_nonneg_left h xp
        _ ≤ _ := by
          have h0 : 0 ≤ draw p u f := (smallBounds hp (k+1) (q+1) u).1
          nlinarith [hx.2]

/-- Bound the terminal payoff by a constant only at possible termination sizes. -/
lemma payoff (hp : p ∈ Set.Icc (0:ℝ) 1) (f : ℕ → ℝ) (k q u : ℕ) (c : ℝ)
    (h : ∀ v ≤ u, q + u ≤ k + v → f v ≤ c) :
    explore p f k q u ≤ c * small p k q u := by
  induction k generalizing q u with
  | zero =>
    cases q with
    | zero => simpa [small, explore] using h u le_rfl (by omega)
    | succ q => simp [small, explore]
  | succ k ih =>
    cases q with
    | zero => simpa [small, explore] using h u le_rfl (by omega)
    | succ q =>
      change draw p u _ ≤ c * draw p u (fun j => small p k (q+j) (u-j))
      rw [← add_zero (c * _), ← drawAffine]
      apply drawMono hp
      intro j hj
      rw [add_zero]
      exact ih (q+j) (u-j) (fun v hv hh => h v (by omega) (by omega))

def tail (n : ℕ) (p : ℝ) (K : ℕ) : ℝ := 1 - small p K 1 (n-1)

/-- Probability of a second small component given that a first small one left
u vertices unseen. The second root is sampled uniformly excluding the first. -/
def nextSmall (n : ℕ) (p : ℝ) (K u : ℕ) : ℝ :=
  1 - (u:ℝ) / ((n:ℝ)-1) * (1 - small p K 1 (u-1))

/-- Inclusion-exclusion on two distinct uniformly chosen roots. -/
def pairTail (n : ℕ) (p : ℝ) (K : ℕ) : ℝ :=
  1 - 2 * small p K 1 (n-1) + explore p (nextSmall n p K) K 1 (n-1)

theorem pairCoupling (hp : p ∈ Set.Icc (0:ℝ) 1) {n K : ℕ} (hn : 1 < n) :
    pairTail n p K ≤ tail n p K ^ 2 + K / ((n:ℝ)-1) + K*K*p := by
  have hN : (0:ℝ) < n - 1 := by exact sub_pos.mpr (by exact_mod_cast hn)
  have pp := hp.1
  let c := (K:ℝ) / (n-1) + K*K*p
  have h : explore p (nextSmall n p K) K 1 (n-1) ≤
      (small p K 1 (n-1) + c) * small p K 1 (n-1) := by
    apply payoff hp
    intro v hv hv'
    have d : small p K 1 (v-1) ≤ small p K 1 (n-1) + K*K*p := by
      let w := n-1-(v-1)
      have hw : (v-1)+w = n-1 := by unfold w; omega
      have hK : w ≤ K := by unfold w; omega
      have hd := smallDelete hp K 1 (v-1) w
      rw [hw] at hd
      exact hd.trans (by gcongr)
    have a : (v:ℝ) / (n-1) ≤ 1 := by
      rw [div_le_one hN]
      exact le_sub_iff_add_le.mpr (by exact_mod_cast (show v+1 ≤ n by omega))
    have b : 1 - (v:ℝ) / (n-1) ≤ (K:ℝ) / (n-1) := by
      rw [sub_le_iff_le_add, ← add_div, one_le_div hN]
      exact sub_le_iff_le_add.mpr (by exact_mod_cast (show n ≤ K+v+1 by omega))
    unfold nextSmall c
    nlinarith [(smallBounds hp K 1 (v-1)).1]
  have cpos : 0 ≤ c := by unfold c; positivity
  unfold pairTail tail
  have h' := mul_le_mul_of_nonneg_left (smallBounds hp K 1 (n-1)).2 cpos
  unfold c at h h'
  linarith

end
end ContinualLearning.ER
