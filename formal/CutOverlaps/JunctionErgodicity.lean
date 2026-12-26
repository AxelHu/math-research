import CutOverlaps.JunctionChain

/-! Stationary occupation charges under pinning, both for a specified state and for the complement of the root. These are the conditional probabilities needed at crossing peaks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

namespace Chain
variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] (p : Chain S)

theorem pinned_at (i : S) : ∀ᵐ x ∂p.pinned i, x 0 = i := by
  refine (ae_map_iff (stitch_m _).aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr ?_
  exact Eventually.of_forall (fun z => stitch_at i z)

theorem initial (i : S) : p.law {x | x 0 = i} = ENNReal.ofReal (p.π i) := by
  have m : MeasurableSet {x : Path S | x 0 = i} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  rw [law,blend_apply _ _ m,tsum_eq_single i]
  · have e : {x | x 0 = i} =ᵐ[p.pinned i] Set.univ :=
      (p.pinned_at i).mono fun x h => propext (iff_of_true h (Set.mem_univ x))
    rw [measure_congr e,measure_univ,mul_one]
  intro j ne
  have a : p.pinned j {x | x 0 = i} = 0 :=
    by simpa only [not_not] using ae_iff.mp ((p.pinned_at j).mono fun _ h => mt (Eq.trans h.symm) ne)
  rw [a,mul_zero]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] in
theorem live (i : S) : ENNReal.ofReal (p.π i) ≠ 0 := (ENNReal.ofReal_pos.mpr (p.pos i)).ne'

theorem visit (i : S) (k : ℤ) : p.law {x | x k = i} = ENNReal.ofReal (p.π i) := by
  have eq : {x : Path S | x k = i} = shift k ⁻¹' {x | x 0 = i} := by
    ext x
    simp [shift]
  rw [eq,(moves p.stationary k).measure_preimage
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).nullMeasurableSet,p.initial]

omit [MeasurableSingletonClass S] [Countable S] in
theorem pinned_le (i : S) {D : Set (Path S)} (m : MeasurableSet D) :
    p.pinned i D ≤ p.law D / ENNReal.ofReal (p.π i) := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (p.live _)) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [law,blend_apply _ _ m,mul_comm]
  exact ENNReal.le_tsum (f := fun j => ENNReal.ofReal (p.π j) * p.pinned j D) i

theorem pinned_visit (i j : S) (k : ℤ) :
    p.pinned i {x | x k = j} ≤ ENNReal.ofReal (p.π j / p.π i) := by
  have h := p.pinned_le i (measurableSet_eq_fun (measurable_pi_apply k)
    (measurable_const (a := j)))
  rwa [p.visit,←ENNReal.ofReal_div_of_pos (p.pos i)] at h

theorem pinned_miss (i : S) (k : ℤ) :
    p.pinned i {x | x k ≠ i} ≤ ENNReal.ofReal ((1-p.π i) / p.π i) := by
  have m : MeasurableSet {x : Path S | x k = i} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have h := p.pinned_le i m.compl
  rw [measure_compl m (measure_ne_top p.law _),measure_univ,p.visit] at h
  rw [ENNReal.ofReal_div_of_pos (p.pos i),ENNReal.ofReal_sub _ (p.pos i).le,ENNReal.ofReal_one]
  exact h

theorem step_at (i j : S) :
    ∀ᵐ x ∂p.link i j, x 0 = i ∧ x 1 = j := by
  apply (ae_map_iff (edge_m _ _).aemeasurable
    ((measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const))).mpr
  exact Eventually.of_forall fun _ => ⟨rfl,rfl⟩

theorem allowed : ∀ᵐ x ∂p.law, 0 < p.P (x 0) (x 1) := by
  apply (blend_ae p.pos).mpr
  intro i
  rw [p.expose,blend,Measure.ae_sum_iff]
  intro j
  rcases (p.nn i j).eq_or_lt with z | pos
  · simp [←z]
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr pos).ne']
  filter_upwards [p.step_at i j] with x hx
  rw [hx.1,hx.2]
  exact pos

theorem legal : ∀ᵐ x ∂p.law, ∀ k : ℤ, 0 < p.P (x k) (x (k+1)) := by
  apply ae_all_iff.mpr
  intro k
  have h := (moves p.stationary k).quasiMeasurePreserving.ae p.allowed
  simpa only [shift,zero_add,add_comm (1:ℤ)] using h

end Chain

end CutOverlaps.History.Tail
end

/-! Finite path probabilities by first-step decomposition, including the full-support criterion along every permitted state word. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

def front (x : Stream S) (r : ℕ) := {y : Stream S | ∀ k < r, y k = x k}

theorem front_zero (x : Stream S) : front x 0 = Set.univ := by
  ext y
  simp [front]

theorem front_step (x : Stream S) (r : ℕ) (i : S) :
    push i ⁻¹' front x (r+1) = if i = x 0 then front (Tape.drop x) r else ∅ := by
  ext y
  change (∀ k < r+1, push i y k = x k) ↔ _
  split_ifs with g
  · constructor
    · exact fun h k hk => h (k+1) (Nat.succ_lt_succ hk)
    intro h k hk
    cases k with
    | zero => exact g
    | succ j => exact h j (Nat.lt_of_succ_lt_succ hk)
  · exact iff_of_false (fun h => g (h 0 (Nat.succ_pos _))) (Set.notMem_empty _)

theorem front_m [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : Stream S) (r : ℕ) : MeasurableSet (front x r) := by
  simp only [front,setOf_forall]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter
    (fun _ => (measurable_pi_apply k) (measurableSet_singleton _)))

namespace Chain
variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] (p : Chain S)

theorem front_step_law (i : S) (x : Stream S) (r : ℕ) :
    p.ray i (front x (r+1)) =
      ENNReal.ofReal (p.P i (x 0)) * p.ray (x 0) (front (Tape.drop x) r) := by
  rw [p.next i,blend_apply _ _ (front_m _ _),tsum_eq_single (x 0)]
  · rw [Measure.map_apply (push_m _) (front_m _ _),front_step,if_pos rfl]
  intro j ne
  rw [Measure.map_apply (push_m _) (front_m _ _),front_step,if_neg ne,measure_empty,mul_zero]

theorem front_real (i : S) (x : Stream S) (r : ℕ) :
    (p.ray i).real (front x (r+1)) = p.P i (x 0) * (p.ray (x 0)).real (front (Tape.drop x) r) := by
  rw [measureReal_def,p.front_step_law,ENNReal.toReal_mul,ENNReal.toReal_ofReal (p.nn _ _)]
  rfl

theorem possible (i : S) (x : Stream S) (r : ℕ)
    (ok : ∀ k < r, 0 < p.P (push i x k) (x k)) :
    0 < p.ray i (front x r) := by
  induction r generalizing i x with
  | zero => rw [front_zero,measure_univ]; exact zero_lt_one
  | succ r ih =>
    rw [p.front_step_law]
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (ok 0 (Nat.succ_pos _))).ne' (ih _ _ ?_).ne'
    intro k hk
    have v := ok (k+1) (Nat.succ_lt_succ hk)
    cases k <;> exact v

theorem reachable (x : Stream S) (r : ℕ) (ok : ∀ k < r, 0 < p.P (x k) (x (k+1))) :
    0 < p.law {y | ∀ k ≤ r, y (k:ℤ) = x k} := by
  let j := x 0
  have h : 0 < p.ray j (front (Tape.drop x) r) := by
    refine p.possible _ _ _ ?_
    intro k hk
    cases k <;> exact ok _ hk
  let B := {y : Path S | ∀ k ≤ r, y (k:ℤ) = x k}
  have mb : MeasurableSet B := by
    simp only [B,setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply _) (measurableSet_singleton _)
  have u : 0 < p.pinned j B := by
    rw [pinned,Measure.map_apply (stitch_m _) mb]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.univ ×ˢ front (Tape.drop x) r) ?_)
    · rw [both,Measure.prod_prod,measure_univ,one_mul]
      exact h
    intro z hz k hk
    cases k with
    | zero => rfl
    | succ i =>
      rw [Nat.cast_succ,stitch_plus]
      exact hz.2 _ (Nat.lt_of_succ_le hk)
  exact pos_iff_ne_zero.mpr fun e => u.ne' (dominated p.pinned (p.pos j) e)

end Chain

end CutOverlaps.History.Tail
end

/-! The two prescribed half-legs succeed with a summably small deficit. This estimate applies to the actual independent conditional state rays. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

namespace Tree
variable (t : Tree)

def descent (i : ℕ) : Stream ℕ := fun k => t.up^[k+1] i
def leg (i r : ℕ) := front (t.descent i) r

theorem leg_m (i r : ℕ) : MeasurableSet (t.leg i r) := front_m _ _

theorem drop_descent (i : ℕ) : Tape.drop (t.descent i) = t.descent (t.up i) := by
  ext k
  exact Function.iterate_succ_apply _ _ _

end Tree

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)

theorem leg_charge (i r : ℕ) {a : ℝ}
    (h : ∀ k < r, t.error n (t.up^[k] i) ≤ a) :
    1 - (w.chain.ray i).real (t.leg i r) ≤ r * a := by
  induction r generalizing i with
  | zero => simp [Tree.leg,front_zero]
  | succ r ih =>
    have next : 1 - (w.chain.ray (t.up i)).real (t.leg (t.up i) r) ≤ r * a := by
      apply ih
      intro k hk
      rw [←Function.iterate_succ_apply]
      exact h (k+1) (Nat.succ_lt_succ hk)
    have e : (w.chain.ray i).real (t.leg i (r+1)) =
        w.jump i (t.up i) * (w.chain.ray (t.up i)).real (t.leg (t.up i) r) := by
      rw [Tree.leg,w.chain.front_real,t.drop_descent]
      rfl
    let v := (w.chain.ray (t.up i)).real (t.leg (t.up i) r)
    have hv : 0 ≤ v := measureReal_nonneg
    have vb : v ≤ 1 := measureReal_le_one
    have l : t.error n i ≤ a := h 0 (Nat.succ_pos r)
    have ha : 0 ≤ a := (t.error_pos _ _).le.trans l
    have cmp : (1 - w.jump i (t.up i)) * v ≤ a :=
      (mul_le_mul_of_nonneg_right (by linarith only [w.prefers i,l] :
        1 - w.jump i (t.up i) ≤ a) hv).trans (mul_le_of_le_one_right ha vb)
    rw [e,Nat.cast_succ]
    change 1 - v ≤ _ at next
    change 1 - w.jump i (t.up i) * v ≤ _
    linarith only [cmp,next]

theorem leg_exact (j : ℕ) :
    1 - (w.chain.ray (j+1)).real (t.leg (j+1) (t.radius n j)) ≤
      (t.radius n j : ℝ) * t.unitPrice n j :=
  w.leg_charge _ _ (fun _ h => t.on_leg h)

end Weights

namespace Tree
variable (t : Tree)

def middle (n j : ℕ) :=
  t.leg (j+1) (t.radius n j) ×ˢ t.leg (j+1) (t.radius n j)

theorem middle_m (n j : ℕ) : MeasurableSet (t.middle n j) :=
  (t.leg_m _ _).prod (t.leg_m _ _)

end Tree

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)

theorem missed (j : ℕ) :
    w.chain.both (j+1) (t.middle n j)ᶜ ≤ ENNReal.ofReal (allowance n j) := by
  have h : (w.chain.both (j+1)).real (t.middle n j)ᶜ ≤ allowance n j := by
    rw [measureReal_compl (t.middle_m _ _),probReal_univ,Tree.middle,
      Chain.both,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    let a := (w.chain.ray (j+1)).real (t.leg (j+1) (t.radius n j))
    have low : 1-a ≤ _ := w.leg_exact j
    change 1-a*a ≤ _
    nlinarith only [low,t.unitPrice_sum n j,sq_nonneg (a-1)]
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal h

theorem missed_total : ∑' j, w.chain.both (j+1) (t.middle n j)ᶜ ≤
    ENNReal.ofReal (scale n) := spend w.missed

end Weights

end CutOverlaps.History.Tail
end

/-! A measurable strict-majority decoder for a countable set, with arbitrary output in the absence of an eventual majority. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def score (a : ℕ → S) (i : S) (n : ℕ) :=
  ∑ k ∈ Finset.range n, if a k = i then (1:ℝ) else 0

def wins (a : ℕ → S) (i : S) := ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 < score a i n

theorem unique_winner {a : ℕ → S} {i j : S} (x : wins a i) (y : wins a j) : i = j := by
  by_contra h
  obtain ⟨n,hi,hj⟩ := (x.and y).exists
  have sum : score a i n + score a j n ≤ n := by
    rw [score,score,←Finset.sum_add_distrib]
    have val (k : ℕ) (_ : k ∈ Finset.range n) :
        (if a k = i then (1:ℝ) else 0) + (if a k = j then (1:ℝ) else 0) ≤ 1 := by
      split_ifs with eq ne
      · exact (h (eq.symm.trans ne)).elim
      all_goals norm_num
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using Finset.sum_le_sum val
  linarith only [sum,hi,hj]

variable [Nonempty S]

def majority (a : ℕ → S) :=
  if h : ∃ i, wins a i then h.choose else Classical.arbitrary S

theorem majority_eq {a : ℕ → S} {i : S} (h : wins a i) : majority a = i := by
  rw [majority,dif_pos (show ∃ j, wins a j from ⟨i,h⟩)]
  exact unique_winner (Classical.choose_spec _) h

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]

omit [Nonempty S] in
theorem wins_m (i : S) : MeasurableSet {a | wins a i} := by
  have score_m (n) : Measurable (fun a => score a i n) := by
    refine Finset.measurable_fun_sum _ (fun k _ => ?_)
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
      measurable_const measurable_const
  simp only [wins,eventually_atTop,setOf_exists,setOf_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter
    fun _ => measurableSet_lt measurable_const (score_m n)

theorem majority_m : Measurable (majority (S := S)) := by
  apply measurable_to_countable
  intro a
  let i := majority a
  have eq : majority ⁻¹' {i} = {x | wins x i} ∪
      ({x | ∃ j, wins x j}ᶜ ∩ { _x | Classical.arbitrary S = i}) := by
    ext x
    by_cases h : ∃ j, wins x j
    · obtain ⟨b,hb⟩ := h
      rw [Set.mem_preimage,mem_singleton_iff,majority_eq hb]
      constructor
      · exact fun e => Or.inl (e ▸ hb)
      rintro (h'|h')
      · exact unique_winner hb h'
      exact (h'.1 ⟨b,hb⟩).elim
    · simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_compl_iff,
        mem_setOf_eq,majority,dif_neg h]
      exact ⟨fun e => Or.inr ⟨h,e⟩,fun g => g.elim
        (fun hi => (h ⟨i,hi⟩).elim) (fun v => v.2)⟩
  rw [show majority a = i from rfl,eq,setOf_exists]
  exact (wins_m i).union ((MeasurableSet.iUnion wins_m).compl.inter
    (measurableSet_eq_fun measurable_const measurable_const))

end CutOverlaps.History.Tail
end

/-! A single event of probability above one half yields strict majorities on both sides. The two intervals start at times zero and minus one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

def Often (P : ℕ → Prop) := ∀ᶠ n : ℕ in atTop,
  (n:ℝ)/2 < ∑ k ∈ Finset.range n, if P k then (1:ℝ) else 0

theorem Often.recover [Nonempty S] {P : ℕ → Prop} (h : Often P)
    {x : ℕ → S} {i : S} (ok : ∀ k, P k → x k = i) : majority x = i := by
  apply majority_eq
  filter_upwards [h] with n hn
  refine hn.trans_le (Finset.sum_le_sum (fun k _ => ?_))
  split_ifs with a b
  · exact le_rfl
  · exact (b (ok k a)).elim
  · exact zero_le_one
  exact le_rfl

theorem often {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (h : Ergodic T μ) {D : Set X} (m : MeasurableSet D)
    (high : 1/2 < μ.real D) : ∀ᵐ x ∂μ, Often (fun k => T^[k] x ∈ D) := by
  obtain ⟨a,ha,b⟩ := exists_between high
  let f : X → ℝ := D.indicator (fun _ => 1)
  have cap (x : X) : f x ≤ 1 := by simp only [f,Set.indicator];split <;> norm_num
  have large : a < ∫ x, f x ∂μ := by
    change a < ∫ x, D.indicator 1 x ∂μ
    rwa [integral_indicator_one m]
  have u := Drift.point_lower h (measurable_const.indicator m)
    ((integrable_const _).indicator m) cap large
  filter_upwards [u] with x hx
  filter_upwards [hx,eventually_gt_atTop 0] with n hn pos
  have t : (n:ℝ)/2 < n*a := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left ha (by positivity)
  exact t.trans_le hn

variable {A : Type*} [MeasurableSpace A] {μ : Measure (Path A)}

theorem reverse_ergodic (h : Ergodic (shift 1) μ) : Ergodic (shift (-1)) μ := by
  refine ⟨moves h.toMeasurePreserving _,⟨?_⟩⟩
  intro D m inv
  have eq := congrArg (fun U => shift 1 ⁻¹' U) inv
  dsimp only at eq
  rw [←preimage_comp,←shift_add,add_neg_cancel,shift_zero,preimage_id] at eq
  exact h.aeconst_set m eq.symm

theorem often_both [IsProbabilityMeasure μ] (h : Ergodic (shift 1) μ)
    {D : Set (Path A)} (m : MeasurableSet D) (high : 1/2 < μ.real D) :
    ∀ᵐ x ∂μ, Often (fun k => shift k x ∈ D) ∧ Often (fun k => shift (-↑k-1) x ∈ D) := by
  have l := reverse_ergodic h
  have f := often h m high
  have b := l.toMeasurePreserving.quasiMeasurePreserving.ae (often l m high)
  filter_upwards [f,b] with x hx hy
  constructor
  · simpa only [shift_iterate,mul_one] using hx
  · have eq (k : ℕ) :
        (shift (-1))^[k] (shift (-1) x) = shift (-↑k-1) x := by
      rw [shift_iterate,mul_neg,mul_one,show -(k:ℤ)-1 = -1 + -↑k by omega,shift_add]
      rfl
    simpa only [eq] using hy

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)

theorem root_often :
    ∀ᵐ x ∂w.chain.law, Often (fun k => x k = 0) ∧ Often (fun k => x (-↑k-1) = 0) := by
  have m : MeasurableSet {x : Path ℕ | x 0 = 0} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have high : 1/2 < w.chain.law.real {x | x 0 = 0} := by
    rw [measureReal_def,w.chain.initial,ENNReal.toReal_ofReal (w.chain.pos _).le]
    exact (by norm_num : (1:ℝ)/2 < 3/4).trans_le (w.choice.root_large w.tiny)
  simpa only [shift,mem_setOf_eq,zero_add] using often_both w.chain.ergodic m high

end Weights

end CutOverlaps.History.Tail
end

/-! Transport any group-valued report to the cut. This handles the constant root report and noisy state reports with the same decoder. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

theorem finite_read {A : Type*} [MeasurableSpace A] [Countable A]
    [Nonempty A] [MeasurableSingletonClass A] (r : ℕ) {f : Stream A → X}
    (h : ∀ x y, (∀ k < r, x k = y k) → f x = f y) : Measurable f := by
  let extend (v : Fin r → A) (k : ℕ) := if a : k < r then v ⟨k,a⟩ else Classical.arbitrary A
  let grab := fun x : Stream A => fun i : Fin r => x i
  have e : f = (f ∘ extend) ∘ grab := by
    ext x
    exact h _ _ fun k hk => by simp only [extend,dif_pos hk,grab]
  rw [e]
  exact (measurable_of_countable _).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

structure Decoder (A S G : Type*) [Group G] where
  state : S → G
  injective : Function.Injective state
  step : A → G
  report : A → G

namespace Decoder
variable {A G : Type*} [Group G] (d : Decoder A S G)

def forward (x : Stream A) : ℕ → G
  | 0 => 1
  | k+1 => forward x k * d.step (x k)

def backward (x : Stream A) : ℕ → G
  | 0 => 1
  | k+1 => backward x k * (d.step (x k))⁻¹

theorem same {x y : Stream A} (k : ℕ) (h : ∀ j < k, x j = y j) :
    d.forward x k = d.forward y k ∧ d.backward x k = d.backward y k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun j l => h j (Nat.lt_succ_of_lt l))
    rw [forward,forward,backward,backward,a,b,h k (Nat.lt_succ_self _)]
    exact ⟨rfl,rfl⟩

def increments (y : Path S) (x : Path A) :=
  ∀ k : ℤ, d.step (x k) = d.state (y k) * (d.state (y (k+1)))⁻¹

variable {y : Path S} {x : Path A}

theorem forward_eq (ok : d.increments y x) (k : ℕ) :
    d.forward (Junction.future x) k = d.state (y 0) * (d.state (y k))⁻¹ := by
  induction k with
  | zero => simp [forward]
  | succ k ih =>
    rw [forward,future_at,ih,ok,Nat.cast_succ]
    group

theorem backward_eq (ok : d.increments y x) (k : ℕ) :
    d.backward (Junction.past x) k = d.state (y 0) * (d.state (y (-↑k)))⁻¹ := by
  induction k with
  | zero => simp [backward]
  | succ k ih =>
    rw [backward,show Junction.past x k = x (-↑k-1) from rfl,ih,ok,sub_add_cancel,Nat.cast_succ,
      show -(↑k+1:ℤ) = -↑k-1 by omega]
    group

variable [Nonempty S]

def left (x : Stream A) := majority (fun k =>
  Function.invFun d.state (d.backward x (k+1) * d.report (x k)))

def right (x : Stream A) := majority (fun k =>
  Function.invFun d.state (d.forward x k * d.report (x k)))

theorem read_left (ok : d.increments y x)
    (h : Often (fun k => d.report (x (-↑k-1)) = d.state (y (-↑k-1)))) :
    d.left (Junction.past x) = y 0 := by
  refine h.recover (x := fun k => Function.invFun d.state
    (d.backward (Junction.past x) (k+1) * d.report (Junction.past x k))) ?_
  intro k hk
  dsimp only
  rw [d.backward_eq ok,show Junction.past x k = x (-↑k-1) from rfl,hk,Nat.cast_succ,
    show -(↑k+1:ℤ) = -↑k-1 by omega,inv_mul_cancel_right,
    Function.leftInverse_invFun d.injective]

theorem read_right (ok : d.increments y x)
    (h : Often (fun k => d.report (x k) = d.state (y k))) : d.right (Junction.future x) = y 0 := by
  refine h.recover (x := fun k => Function.invFun d.state
    (d.forward (Junction.future x) k * d.report (Junction.future x k))) ?_
  intro k hk
  dsimp only
  rw [d.forward_eq ok,future_at,hk,inv_mul_cancel_right,
    Function.leftInverse_invFun d.injective]

end Decoder

end CutOverlaps.History.Tail
end

/-! The same group transport recovers all hidden states on each half-line. Measurability uses only the finite visible prefix, imposing no topology or measurability assumptions on the ambient group. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

namespace Decoder
variable {A G : Type*} [Group G] (d : Decoder A S G)

variable [Nonempty S]

def recoverLeft (i : S) (x : Stream A) := fun k =>
  Function.invFun d.state ((d.backward x (k+1))⁻¹ * d.state i)

def recoverRight (i : S) (x : Stream A) := fun k =>
  Function.invFun d.state ((d.forward x (k+1))⁻¹ * d.state i)

theorem recover_left {x : Path A} {y : Path S} (h : d.increments y x) :
    d.recoverLeft (y 0) (Junction.past x) = Junction.past y := by
  funext k
  simp only [recoverLeft,d.backward_eq h,Nat.cast_succ,mul_inv_rev,inv_inv,
    inv_mul_cancel_right,Function.leftInverse_invFun d.injective _]
  rw [show -(↑k+1:ℤ) = -↑k-1 by omega]
  rfl

theorem recover_right {x : Path A} {y : Path S} (h : d.increments y x) :
    d.recoverRight (y 0) (Junction.future x) = Tape.drop (Junction.future y) := by
  funext k
  simp only [recoverRight,d.forward_eq h,Nat.cast_succ,mul_inv_rev,inv_inv,
    inv_mul_cancel_right,Function.leftInverse_invFun d.injective _,Tape.drop,future_at]

variable [MeasurableSpace A] [Countable A] [Nonempty A] [MeasurableSingletonClass A]
variable [MeasurableSpace S]

theorem recoverLeft_m (i : S) : Measurable (d.recoverLeft i) := by
  apply measurable_pi_lambda
  intro k
  refine finite_read (k+1) ?_
  intro x y h
  simp only [recoverLeft,(d.same _ h).2]

theorem recoverRight_m (i : S) : Measurable (d.recoverRight i) := by
  apply measurable_pi_lambda
  intro k
  refine finite_read (k+1) ?_
  intro x y h
  simp only [recoverRight,(d.same _ h).1]

variable [Countable S] [MeasurableSingletonClass S]

theorem left_m : Measurable d.left := by
  apply majority_m.comp
  apply measurable_pi_lambda
  intro k
  refine finite_read (k+1) ?_
  intro x y h
  simp only [(d.same _ h).2,h k (Nat.lt_succ_self k)]

theorem right_m : Measurable d.right := by
  apply majority_m.comp
  apply measurable_pi_lambda
  intro k
  refine finite_read (k+1) ?_
  intro x y h
  simp only [(d.same k (fun j l => h j (Nat.lt_succ_of_lt l))).1,h k (Nat.lt_succ_self k)]

end Decoder

end CutOverlaps.History.Tail
end

/-! For the constant identity report, the stationary state path determines both target majorities before the digit randomization is drawn. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)
variable {A G : Type*} [Group G] (d : Decoder A ℕ G)

theorem read (report : ∀ x, d.report x = d.state 0) :
    ∀ᵐ y ∂w.chain.law, ∀ x : Path A, d.increments y x →
      d.left (Junction.past x) = y 0 ∧ d.right (Junction.future x) = y 0 := by
  filter_upwards [w.root_often] with y hy
  intro x ok
  exact ⟨d.read_left ok (by simpa only [report,d.injective.eq_iff,eq_comm] using hy.2),
    d.read_right ok (by simpa only [report,d.injective.eq_iff,eq_comm] using hy.1)⟩

theorem read_pinned (report : ∀ x, d.report x = d.state 0) (i : ℕ) :
    ∀ᵐ z ∂w.chain.both i, ∀ x : Path A, d.increments (stitch i z) x →
      d.left (Junction.past x) = i ∧ d.right (Junction.future x) = i := by
  have h := (dominated w.chain.pinned (w.chain.pos i)).ae_le (w.read d report)
  exact ae_of_ae_map (stitch_m _).aemeasurable h

theorem pinned_edges (i : ℕ) :
    ∀ᵐ z ∂w.chain.both i, ∀ k, t.edge (stitch i z k) (stitch i z (k+1)) := by
  have h := (dominated w.chain.pinned (w.chain.pos i)).ae_le w.chain.legal
  filter_upwards [ae_of_ae_map (stitch_m _).aemeasurable h] with z hz
  exact fun k => (w.jump_edge _ _).mp (hz k)

end Weights

namespace Decoder
variable {A G : Type*} [Group G] [Nonempty S] (d : Decoder A S G)

theorem rays {x : Path A} {i : S} {z : Stream S × Stream S} (ok : d.increments (stitch i z) x) :
    d.recoverLeft i (Junction.past x) = z.1 ∧ d.recoverRight i (Junction.future x) = z.2 := by
  have a := d.recover_left ok
  have b := d.recover_right ok
  rw [stitch_at] at a b
  refine ⟨a.trans ?_,b.trans ?_⟩
  · have e := congrArg Prod.fst (cut_sew (z.1,push i z.2))
    exact e
  exact congrArg (fun v => Tape.drop v.2) (cut_sew (z.1,push i z.2))

end Decoder

end CutOverlaps.History.Tail
end
