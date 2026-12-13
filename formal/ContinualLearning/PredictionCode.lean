import Mathlib.Data.Nat.Log
import ContinualLearning.PredictionAchieve

/-! An achievable representation for the finite graph model. The encoder and update
read only masked edge tables, and the same state can be passed to further updates. -/
namespace ContinualLearning.Prediction
open scoped Classical
variable {V G : Type} [Group G]

/-- One representative and one relative transform per vertex. -/
abbrev Packet (V G : Type) := V → V × G
abbrev Table (V G : Type) := SimpleGraph V × (V → V → G)

noncomputable def transcript (A : SimpleGraph V) (H : V → G) : Table V G :=
  (A, fun i j => if A.Adj i j then H i * (H j)⁻¹ else 1)

noncomputable def representative (A : SimpleGraph V) (i : V) :=
  Classical.choose (show ∃ j, A.Reachable i j from ⟨i, SimpleGraph.Reachable.rfl⟩)

theorem sameRoot (A : SimpleGraph V) (i : V) :
    A.Reachable i (representative A i) := by
  exact Classical.choose_spec (show ∃ j, A.Reachable i j from ⟨i, SimpleGraph.Reachable.rfl⟩)

theorem rootEq (A : SimpleGraph V) (i j : V) :
    representative A i = representative A j ↔ A.Reachable i j := by
  constructor
  · intro eq
    exact ((sameRoot A i).trans (by rw [eq]; exact (sameRoot A j).symm))
  · intro path
    have same : A.Reachable i = A.Reachable j := funext (fun _ => propext
      ⟨path.symm.trans, path.trans⟩)
    unfold representative
    congr 1

noncomputable def packet (A : SimpleGraph V) (H : V → G) : Packet V G :=
  fun i => (representative A i, H i * (H (representative A i))⁻¹)

noncomputable def readPacket (s : Packet V G) (i j : V) :=
  if (s i).1 = (s j).1 then (s i).2 * (s j).2⁻¹ else 1

theorem readEq (A : SimpleGraph V) (H : V → G) (i j : V) :
    readPacket (packet A H) i j = interpolate A i j H := by
  unfold readPacket interpolate packet
  simp only [rootEq]
  split
  · rename_i path
    rw [(rootEq _ _ _).mpr path]
    group
  · rfl

theorem oldReach {A A' : SimpleGraph V} {H H' : V → G}
    (eq : packet A H = packet A' H') {i j : V} (path : A.Reachable i j) :
    A'.Reachable i j := by
  have h : (packet A H i).1 = (packet A H j).1 := (rootEq _ _ _).mpr path
  rw [eq] at h
  exact (rootEq _ _ _).mp h

theorem combinedReach {A A' : SimpleGraph V} {H H' : V → G}
    (eq : packet A H = packet A' H') (B : SimpleGraph V)
    {i j : V} (path : (A ⊔ B).Reachable i j) :
    (A' ⊔ B).Reachable i j := by
  obtain ⟨w⟩ := path
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons e _ ih =>
    apply SimpleGraph.Reachable.trans _ ih
    rcases (SimpleGraph.sup_adj _ _ _ _).mp e with a | b
    · exact (oldReach eq a.reachable).mono le_sup_left
    · exact b.reachable.mono le_sup_right

theorem combinedEq {A A' : SimpleGraph V} {H H' : V → G}
    (eq : packet A H = packet A' H') (B : SimpleGraph V)
    (beq : transcript B H = transcript B H') (i j : V) :
    interpolate (A ⊔ B) i j H = interpolate (A' ⊔ B) i j H' := by
  have pathEq : (A ⊔ B).Reachable i j ↔ (A' ⊔ B).Reachable i j :=
    ⟨combinedReach eq B, combinedReach eq.symm B⟩
  unfold interpolate
  simp only [pathEq]
  split
  · rename_i h
    refine Graph.connected (A ⊔ B) H' ⟨H,?_⟩ (pathEq.mpr h)
    intro a b edge
    rcases (SimpleGraph.sup_adj _ _ _ _).mp edge with ha | hb
    · have same := congrArg (fun p => readPacket p a b) eq
      simp only [readEq, interpolate, ha.reachable, oldReach eq ha.reachable, if_true] at same
      exact same
    · have same := congrArg (fun t : Table V G => t.2 a b) beq
      simpa [transcript, hb] using same
  · rfl


theorem packetEq {A A' : SimpleGraph V} {H H' : V → G}
    (eq : packet A H = packet A' H') (B : SimpleGraph V)
    (beq : transcript B H = transcript B H') :
    packet (A ⊔ B) H = packet (A' ⊔ B) H' := by
  funext i
  have roots : representative (A ⊔ B) i = representative (A' ⊔ B) i := by
    have same : (A ⊔ B).Reachable i = (A' ⊔ B).Reachable i :=
      funext fun _ => propext ⟨combinedReach eq B, combinedReach eq.symm B⟩
    unfold representative
    congr 1
  have label := combinedEq eq B beq i (representative (A ⊔ B) i)
  simp only [interpolate, sameRoot, combinedReach eq B (sameRoot (A ⊔ B) i), if_true] at label
  unfold packet
  rw [← roots, label]

theorem existsUpdate :
    ∃ update : Packet V G → Table V G → Packet V G, ∀ A B H,
      update (packet A H) (transcript B H) = packet (A ⊔ B) H := by
  classical
  let f := fun t : SimpleGraph V × SimpleGraph V × (V → G) =>
    (packet t.1 t.2.2, transcript t.2.1 t.2.2)
  let g := fun t : SimpleGraph V × SimpleGraph V × (V → G) => packet (t.1 ⊔ t.2.1) t.2.2
  have fact : Function.FactorsThrough g f := by
    rintro ⟨A,B,H⟩ ⟨A',B',H'⟩ e
    change (packet A H, transcript B H) = (packet A' H', transcript B' H') at e
    obtain ⟨old,new⟩ := Prod.mk.inj e
    have same : B = B' := congrArg Prod.fst new
    subst B'
    exact packetEq old B new
  have ne : Nonempty (Packet V G) := ⟨fun i => (i,1)⟩
  obtain ⟨u,hu⟩ := (Function.factorsThrough_iff _).mp fact
  exact ⟨fun s d => u (s,d), fun A B H => (congrFun hu (A,B,H)).symm⟩

theorem emptyPacket (H : V → G) :
    packet (⊥ : SimpleGraph V) H = fun i => (i,1) := by
  funext i
  have same : representative (⊥ : SimpleGraph V) i = i := by
    have path := sameRoot (⊥ : SimpleGraph V) i
    simpa [eq_comm] using path
  simp [packet, same]

omit [Group G] in
theorem packetSize [Fintype V] [DecidableEq V] [Fintype G] :
    Fintype.card (Packet V G) =
    (Fintype.card V * Fintype.card G) ^ Fintype.card V := by
  simp [Packet]

/-- The very same update is used at both stages, first from the constant packet.
The target graph is the union and scoring is under a uniform hidden assignment. -/
theorem twoStageAchievable [Fintype V] [DecidableEq V] [Fintype G]
    (hn : 1 < (Fintype.card V : ℝ)) :
    ∃ update : Packet V G → Table V G → Packet V G, ∀ A B,
      let out := fun i j H =>
        readPacket (update (update (fun i => (i,1)) (transcript A H)) (transcript B H)) i j
      let g := (Fintype.card G : ℝ)
      pairMean (score out) = 1/g + (1-1/g)*pairMean (linked (A ⊔ B)) := by
  obtain ⟨up, ok⟩ := existsUpdate (V := V) (G := G)
  refine ⟨up, fun A B => ?_⟩
  have fromEmpty (H : V → G) : up (fun i => (i,1)) (transcript A H) = packet A H := by
    simpa only [emptyPacket, bot_sup_eq] using ok ⊥ A H
  have outEq : (fun i j H =>
      readPacket (up (up (fun i => (i,1)) (transcript A H)) (transcript B H)) i j) =
        interpolate (G := G) (A ⊔ B) := by
    funext i j H
    rw [fromEmpty H, ok, readEq]
  dsimp only
  rw [outEq]
  exact (edgeOptimal (G := G) (A ⊔ B) hn).1

omit [Group G] in
theorem packetBits [Fintype V] [DecidableEq V] [Fintype G] :
    Nat.clog 2 (Fintype.card (Packet V G)) ≤
      Fintype.card V * (Nat.clog 2 (Fintype.card V) + Nat.clog 2 (Fintype.card G)) := by
  rw [packetSize, Nat.clog_le_iff_le_pow (by decide : 1 < 2), mul_comm (Fintype.card V) (_ + _),
    pow_mul, pow_add]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl

open scoped Asymptotics

/-- For a fixed alphabet the packet needs at most O(n log n) bits. -/
theorem packetBigO (G : Type) [Fintype G] :
    (fun n : ℕ => (Nat.clog 2 (Fintype.card (Packet (Fin n) G)) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * Real.log n) := by
  refine Asymptotics.IsBigO.of_bound (4 / Real.log 2) ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℕ),
    Filter.eventually_ge_atTop (Fintype.card G)] with n hn hg
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hn)
  have hnlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hle
  have hpow : (2:ℝ) ^ (Nat.clog 2 n - 1) < n :=
    by exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hclog := Real.log_le_log (by positivity) hpow.le
  rw [Real.log_pow, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one] at hclog
  have large : (Nat.clog 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log n := by linarith
  have bits := packetBits (V := Fin n) (G := G)
  rw [Fintype.card_fin] at bits
  have raw := bits.trans (Nat.mul_le_mul_left n
    (Nat.add_le_add_left (Nat.clog_mono_right 2 hg) (Nat.clog 2 n)))
  have converted : (Nat.clog 2 (Fintype.card (Packet (Fin n) G)) : ℝ) ≤
      (n:ℝ) * ((Nat.clog 2 n : ℝ) + (Nat.clog 2 n : ℝ)) := by exact_mod_cast raw
  dsimp
  rw [abs_of_nonneg (by positivity), abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (hlog.le.trans hnlog))]
  refine converted.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  nlinarith [mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α := ℝ) n)]

end ContinualLearning.Prediction
