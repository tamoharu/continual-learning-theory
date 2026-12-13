import ContinualLearning.Bound
import ContinualLearning.FullCode
import ContinualLearning.FixedPoint
import ContinualLearning.Sparse
import ContinualLearning.LinkLimit

/-! Memory theorem for two independent sparse graph samples. Every optimization
below includes arbitrary finite state alphabets and randomization independent
of the input. The witness distribution of graphs is an explicit product. -/
namespace ContinualLearning.ER
noncomputable section
open Prediction Filter Topology Asymptotics
open scoped Classical

def rho (b : ℝ) := Classical.choose (existsMaximal b)

theorem rho_mem (b : ℝ) : rho b ∈ Set.Icc (0:ℝ) 1 :=
  (Classical.choose_spec (existsMaximal b)).1

theorem rho_fixed (b : ℝ) : rho b = 1 - Real.exp (-b*rho b) :=
  (Classical.choose_spec (existsMaximal b)).2.1

theorem rho_max (b : ℝ) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - Real.exp (-b*x) → x ≤ rho b :=
  (Classical.choose_spec (existsMaximal b)).2.2

def limitScore (g : ℕ) (t : ℝ) := level g ((rho t)^2)
def scale (n : ℕ) := (n:ℝ) * Real.log n

theorem scale_nn (n : ℕ) (hn : 1 < n) : 0 ≤ scale n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

variable {G : Type} [Group G] [Fintype G] {a b : ℝ} {n q g : ℕ}

theorem level_bound (hg : 2 ≤ g) {x y : ℝ} :
    |level g x - level g y| ≤ |x - y| := by
  have pos : 1 < (g:ℝ) := by exact_mod_cast (show 1 < g by omega)
  have h1 : 1/(g:ℝ) < 1 := (div_lt_one (by linarith)).mpr pos
  have h2 : 0 < 1/(g:ℝ) := by positivity
  unfold level
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem strict_gain (hg : 2 ≤ g) (ha : 0 < a) (hb : 1 < a+b) :
    limitScore g b < limitScore g (a+b) := by
  have p : 1 < (g:ℝ) := by exact_mod_cast (show 1 < g by omega)
  have h : 1/(g:ℝ) < 1 := (div_lt_one (by linarith)).mpr p
  have lt := fixed_strict (show b < a+b by linarith) hb (rho_mem b).1
    (rho_fixed b) (rho_max (a+b))
  unfold limitScore level
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ lt (rho_mem b).1 (by decide)) (by linarith)) _

/-- Uniform in the implementation and the probability space. -/
theorem converse (hg : 2 ≤ Fintype.card G) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ c * scale n →
      ∀ {Ω Ξ S : Type} [Fintype Ω] [Fintype Ξ] [Fintype S]
        {A : Ω → Net n} {μ : Ω → ℝ} {B : Ξ → Net n} {ν : Ξ → ℝ},
        Law A μ (sparse a n) → Law B ν (sparse b n) → Fintype.card S ≤ 2^q →
        ∀ (enc : Write S G n) (dec : Read S G n),
        success A μ B ν enc dec ≤ limitScore (Fintype.card G) b + ε := by
  obtain ⟨c,hc,ev⟩ := rate hg a b (rho b) ha hb (rho_mem b) (rho_max b) ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [ev,eventually_gt_atTop 1] with n u hn
  intro q hq Ω Ξ S _ _ _ A μ B ν first second budget enc dec
  exact u q (by simpa only [scale, mul_assoc] using hq) _
    (finiteBound first second hn hg budget enc dec)

/-- Randomness selects an entire write/read strategy before observations.
The two graphs use independent Bernoulli coins on unordered pairs. -/
def attainable (G : Type) [Group G] [Fintype G] (a b : ℝ) (n q : ℕ) : Set ℝ :=
  {x | ∃ (S R : Type) (fs : Fintype S) (_fr : Fintype R),
    @Fintype.card S fs ≤ 2^q ∧
    ∃ (π : R → ℝ) (enc : R → Write S G n) (dec : R → Read S G n),
      (∀ r, 0 ≤ π r) ∧ (∑ r, π r) = 1 ∧ x = ∑ r, π r *
        success coinGraph (coinWeight (sparse a n)) coinGraph (coinWeight (sparse b n))
          (enc r) (dec r)}

def optimum (G : Type) [Group G] [Fintype G] (a b : ℝ) (n q : ℕ) :=
  sSup (attainable G a b n q)

def unrestricted (G : Type) [Group G] [Fintype G] (a b : ℝ) (n : ℕ) :=
  sSup (⋃ q, attainable G a b n q)

def bits (G : Type) [Fintype G] (n : ℕ) :=
  Nat.clog 2 (Fintype.card (Packet (Fin n) G))

theorem deterministic {S : Type} [Fintype S] (budget : Fintype.card S ≤ 2^q)
    (enc : Write S G n) (dec : Read S G n) :
    success coinGraph (coinWeight (sparse a n)) coinGraph (coinWeight (sparse b n)) enc dec
      ∈ attainable G a b n q := by
  refine ⟨S, Unit, inferInstance, inferInstance, budget, fun _ => 1, fun _ => enc,
    fun _ => dec, fun _ => zero_le_one, by simp, by simp⟩

theorem mix_bound {x M : ℝ} (hx : x ∈ attainable G a b n q)
    (h : ∀ {S : Type} [Fintype S], Fintype.card S ≤ 2^q →
      ∀ (enc : Write S G n) (dec : Read S G n),
        success coinGraph (coinWeight (sparse a n)) coinGraph (coinWeight (sparse b n)) enc dec
          ≤ M) : x ≤ M := by
  obtain ⟨S,R,fs,fr,budget,π,enc,dec,hπ,h1,rfl⟩ := hx
  calc
    _ ≤ ∑ r, π r * M := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (h budget (enc r) (dec r)) (hπ r)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]


/-- A fixed improvement over the future-only limit costs Ω(n log n) bits,
even for randomized strategies. -/
theorem lowerBound (hg : 2 ≤ Fintype.card G) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, ∀ x ∈ attainable G a b n q,
      limitScore (Fintype.card G) b + ε ≤ x → c * scale n < (q:ℝ) := by
  obtain ⟨c,hc,ev⟩ := converse hg ha hb (show 0 < ε/2 by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [ev, sparse_valid a ha.1, sparse_valid b hb] with n u pa pb
  intro q x hx hx'
  by_contra! small
  have bound := mix_bound hx (fun budget enc dec =>
    u q small (coinLaw pa.1 pa.2) (coinLaw pb.1 pb.2) budget enc dec)
  linarith

theorem baseline (hg : 2 ≤ Fintype.card G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, ∃ x ∈ attainable G a b n q,
      |x - limitScore (Fintype.card G) b| ≤ ε := by
  have lim := linkLimit (sparse b) b (rho b) (sparse_valid b hb) (sparse_lim b) hb
    (rho_mem b) (rho_fixed b) (rho_max b) ε he
  filter_upwards [lim,sparse_valid a ha,sparse_valid b hb,eventually_gt_atTop 1]
    with n h pa pb hn
  intro q
  have first := coinLaw (V := Fin n) pa.1 pa.2
  have second := coinLaw (V := Fin n) pb.1 pb.2
  obtain ⟨enc,dec,eq⟩ := emptyLower first second hn G
  refine ⟨_,deterministic (by simp; exact Nat.one_le_pow _ _ (by decide) : Fintype.card Unit ≤ 2^q) enc dec,?_⟩
  rw [eq]
  exact (level_bound hg).trans (h _ _ second)

/-- A single packet attains the unrestricted optimum, including in the
presence of arbitrary shared finite randomness. -/
theorem fullValue (hg : 2 ≤ Fintype.card G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      unrestricted G a b n ∈ attainable G a b n (bits G n) ∧
      |unrestricted G a b n - limitScore (Fintype.card G) (a+b)| ≤ ε := by
  have lim := linkLimit (combined a b) (a+b) (rho (a+b)) (combined_valid a b ha hb)
    (combined_lim a b) (add_nonneg ha hb) (rho_mem _) (rho_fixed _) (rho_max _) ε he
  filter_upwards [lim,sparse_valid a ha,sparse_valid b hb,eventually_gt_atTop 1]
    with n h pa pb hn
  have first := coinLaw (V := Fin n) pa.1 pa.2
  have second := coinLaw (V := Fin n) pb.1 pb.2
  obtain ⟨enc,dec,eq⟩ := completeLower first second hn G
  have mem := deterministic (a := a) (b := b) (q := bits G n)
    (Nat.le_pow_clog (by decide : 1 < 2) _) enc dec
  rw [eq] at mem
  have top : IsGreatest (⋃ q, attainable G a b n q)
      (level (Fintype.card G) (links (fun w : (Sym2 (Fin n) → Bool) × (Sym2 (Fin n) → Bool) =>
        coinGraph w.1 ⊔ coinGraph w.2) (fun w => coinWeight (sparse a n) w.1 *
          coinWeight (sparse b n) w.2))) := by
    refine ⟨Set.mem_iUnion.mpr ⟨_,mem⟩, ?_⟩
    intro x hx
    obtain ⟨q,hx⟩ := Set.mem_iUnion.mp hx
    exact mix_bound hx fun _ e d => completeUpper first second hn e d
  rw [unrestricted,top.csSup_eq]
  exact ⟨mem,(level_bound hg).trans (h _ _ (first.union second))⟩

theorem fullLimit (hg : 2 ≤ Fintype.card G) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (unrestricted G a b) atTop (𝓝 (limitScore (Fintype.card G) (a+b))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [fullValue hg ha hb (show 0 < ε/2 by positivity)] with n h
  rw [Real.dist_eq]
  exact h.2.trans_lt (by linarith)

/-- The optimal success probability with sub-n-log-n memory converges to
the future-only value. Includes the old critical point a = 1. -/
theorem smallMemory (hg : 2 ≤ Fintype.card G) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (q : ℕ → ℕ)
    (small : (fun n => (q n:ℝ)) =o[atTop] scale) :
    Tendsto (fun n => optimum G a b n (q n)) atTop (𝓝 (limitScore (Fintype.card G) b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨c,hc,ev⟩ := lowerBound hg ha hb he'
  filter_upwards [ev,small.bound hc,baseline hg ha.1 hb he',eventually_gt_atTop 1]
    with n h small' base hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q n)),
    abs_of_nonneg (scale_nn n hn)] at small'
  obtain ⟨x,hx,near⟩ := base (q n)
  have up : limitScore (Fintype.card G) b + ε/2 ∈ upperBounds (attainable G a b n (q n)) :=
    fun y hy => le_of_not_ge fun gt => (not_lt_of_ge small') (h _ _ hy gt)
  have lo := le_csSup (show BddAbove (attainable G a b n (q n)) from ⟨_,up⟩) hx
  have hi := csSup_le (show (attainable G a b n (q n)).Nonempty from ⟨x,hx⟩) up
  rw [Real.dist_eq, optimum, abs_lt]
  rw [abs_le] at near
  constructor <;> linarith


/-- Any fraction of the actual finite-size gain, including 100%. -/
def targetScore (G : Type) [Group G] [Fintype G] (a b θ : ℝ) (n : ℕ) :=
  optimum G a b n 0 + θ * (unrestricted G a b n - optimum G a b n 0)

def sufficient (G : Type) [Group G] [Fintype G] (a b θ : ℝ) (n : ℕ) : Set ℕ :=
  {q | ∃ x ∈ attainable G a b n q, targetScore G a b θ n ≤ x}

def minimumBits (G : Type) [Group G] [Fintype G] (a b θ : ℝ) (n : ℕ) :=
  sInf (sufficient G a b θ n)

theorem minimumBounds (hg : 2 ≤ Fintype.card G) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (gap : limitScore (Fintype.card G) b < limitScore (Fintype.card G) (a+b))
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, minimumBits G a b θ n ∈ sufficient G a b θ n ∧
      c * scale n < (minimumBits G a b θ n : ℝ) ∧ minimumBits G a b θ n ≤ bits G n := by
  let base := limitScore (Fintype.card G) b
  let high := limitScore (Fintype.card G) (a+b)
  let ε := θ * (high - base) / 2
  have positive : 0 < θ * (high - base) := mul_pos hθ.1 (sub_pos.mpr gap)
  have he : 0 < ε := by unfold ε; linarith
  have zero : Tendsto (fun n => optimum G a b n 0) atTop (𝓝 base) := by
    apply smallMemory hg ha hb (fun _ => 0)
    simp
  have full : Tendsto (unrestricted G a b) atTop (𝓝 high) := fullLimit hg ha.1 hb
  have near : Tendsto (targetScore G a b θ) atTop (𝓝 (base + θ * (high - base))) :=
    zero.add (tendsto_const_nhds.mul (full.sub zero))
  have gt : base + ε < base + θ * (high - base) := by unfold ε; linarith
  obtain ⟨c,hc,ev⟩ := lowerBound hg ha hb he
  refine ⟨c,hc,?_⟩
  filter_upwards [ev,near.eventually_const_le gt,
    (full.sub zero).eventually_const_le (sub_pos.mpr gap),fullValue hg ha.1 hb he]
    with n low target pos mem
  have feasible : bits G n ∈ sufficient G a b θ n := by
    refine ⟨_,mem.1,?_⟩
    change 0 ≤ unrestricted G a b n - optimum G a b n 0 at pos
    unfold targetScore
    linarith [mul_le_of_le_one_left pos hθ.2]
  have best : minimumBits G a b θ n ∈ sufficient G a b θ n :=
    Nat.sInf_mem ⟨_,feasible⟩
  refine ⟨best,?_,Nat.sInf_le feasible⟩
  obtain ⟨x,hx,hx'⟩ := best
  exact low _ x hx (target.trans hx')

/-- Sharp order of the minimum bit budget, with the minimum taken over
all strategies attaining a fixed fraction of the actual finite-n gain. -/
theorem memoryTheta (hg : 2 ≤ Fintype.card G) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (gap : limitScore (Fintype.card G) b < limitScore (Fintype.card G) (a+b))
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0:ℝ) 1) :
    (fun n => (minimumBits G a b θ n : ℝ)) =Θ[atTop] scale := by
  obtain ⟨c,hc,ev⟩ := minimumBounds hg ha hb gap hθ
  constructor
  · refine IsBigO.trans ?_ (packetBigO G)
    apply IsBigO.of_bound'
    filter_upwards [ev] with n h
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast h.2.2
  · apply IsBigO.of_bound (1/c)
    filter_upwards [ev,eventually_gt_atTop 1] with n h hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (scale_nn n hn), Nat.abs_cast]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
    exact h.2.1.le

theorem sparseMemoryTheta (hg : 2 ≤ Fintype.card G) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hb : 0 ≤ b) (above : 1 < a+b) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0:ℝ) 1) :
    (fun n => (minimumBits G a b θ n : ℝ)) =Θ[atTop] (fun n => (n:ℝ) * Real.log n) :=
  memoryTheta hg ⟨ha.1.le,ha.2⟩ hb (strict_gain hg ha.1 above) hθ

end
end ContinualLearning.ER
