import CutOverlaps.BorderRecordWeights

/-! The cost on large likelihood ratios is paid entirely by the exceptional branches at nonempty states. The prescribed function need not be continuous. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R]

theorem unsafe_mass (s : Node N quiet) :
    p.lane b s {x | headRaw x ∉ safe s} = ENNReal.ofReal (p.risk s) := by
  have e : {x : Stream (Letter N R) | headRaw x ∉ safe s} =
      headRaw ⁻¹' (danger s : Set (Raw N)) := by
    ext x
    exact Finset.mem_compl.symm
  rw [e,←Measure.map_apply headRaw_m (Finset.measurableSet _),p.lane_raw,roll,
    atoms_fin (fun a => (p.draw_pos _ a).le),p.draw_rare]

theorem large_likelihood (s : Node N quiet) (c : p.limit ≤ 1+ε) :
    p.lane b s {x | 1+ε < p.ratio b s x} ≤ ENNReal.ofReal (p.risk s) := by
  rw [←p.unsafe_mass b s]
  apply measure_mono_ae
  filter_upwards [p.safe_bound b s] with x hx
  exact fun h m => not_lt_of_ge ((hx m).trans c) h

theorem row_cost (s : Node N quiet) (e : 0 < ε) (c : p.limit ≤ 1+ε)
    (m : MonotoneOn p.Ω (Ici 1)) :
    (∫⁻ x in {x | 1+ε < p.ratio b s x}, ENNReal.ofReal (p.Ω (p.ratio b s x))
      ∂p.lane b s) ≤ ENNReal.ofReal p.τ := by
  let E := {x | 1+ε < p.ratio b s x}
  have me : MeasurableSet E := measurableSet_lt measurable_const (p.ratio_m b s)
  by_cases h : s = home
  · subst s
    have z : p.lane b (home : Node N quiet) {x | 1+ε < p.ratio b (home : Node N quiet) x} = 0 := by
      refine measure_mono_null ?_ (p.base_bound b (quiet := quiet))
      intro x hx h'
      exact not_lt_of_ge (h'.trans c) hx
    rw [Measure.restrict_eq_zero.mpr z,lintegral_zero_measure]
    exact zero_le _
  have dom : 1 ≤ 1/p.bound s :=
    (one_le_div (p.bound_pos s)).mpr ((p.funded s).trans (p.mark_small s))
  refine le_trans (b := ∫⁻ _ in E, ENNReal.ofReal (p.Ω (1/p.bound s)) ∂p.lane b s) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem me,ae_restrict_of_ae (p.ratio_bound b s)] with x hx hx'
    have l : 1 ≤ p.ratio b s x := (le_add_of_nonneg_right e.le).trans (le_of_lt hx)
    exact ENNReal.ofReal_le_ofReal (m l dom
      (hx'.trans (one_div_le_one_div_of_le (p.bound_pos s) (p.funded s))))
  rw [setLIntegral_const,mul_comm]
  refine (mul_le_mul_left (p.large_likelihood b s c) _).trans ?_
  rw [←ENNReal.ofReal_mul (p.risk_pos s).le]
  exact ENNReal.ofReal_le_ofReal (p.charge h)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The main writing state carries almost all the mass. Its entropy is continuous up to the law uniform on the N safe symbols. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

def homeFee (N : ℕ) (t : ℝ) :=
  fee (fun a : Raw N => if a ∈ normal N then (1-t)/N else t/3)

theorem continuous_fee (N : ℕ) : Continuous (homeFee N) := by
  unfold homeFee fee
  refine continuous_finset_sum _ fun a _ => Real.continuous_negMulLog.comp ?_
  by_cases h : a ∈ normal N
  · simp only [if_pos h]
    fun_prop
  simp only [if_neg h]
  fun_prop

theorem home_zero (N : ℕ) [NeZero N] : homeFee N 0 = Real.log N := by
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [homeFee,fee,←Finset.sum_subset (Finset.subset_univ (normal N))
    (fun a _ h => by simp [h])]
  have e : ∑ a ∈ normal N, Real.negMulLog
      (if a ∈ normal N then (1-(0:ℝ))/N else 0/3) =
      ∑ _ ∈ normal N, Real.negMulLog (1/N) :=
    Finset.sum_congr rfl (fun a h => by simp [h])
  rw [e,Finset.sum_const,normal_card,nsmul_eq_mul,one_div]
  simp only [Real.negMulLog_def,Real.log_inv]
  field_simp

variable [Fintype R]

theorem home_fee : fee (p.draw (home : Node N quiet)) = homeFee N p.η := by
  have a : safe (home : Node N quiet) = normal N := safe_home 0
  simp [homeFee,fee,draw,p.risk_home,danger_card,a,normal_card]

theorem fee_pos (s : Node N quiet) : 0 ≤ fee (p.draw s) :=
  fee_nn (p.draw_pos s) (p.draw_sum s)

theorem fee_top (s : Node N quiet) : fee (p.draw s) ≤ Real.log ((N:ℝ)+3) := by
  have h := fee_max (p.draw_pos s) (p.draw_sum s)
  simpa only [raw_card,Nat.cast_add,Nat.cast_ofNat] using h

theorem fee_int (quiet : R) : Integrable (fun s => fee (p.draw s)) (p.steady quiet) := by
  exact (integrable_const (Real.log ((N:ℝ)+3))).mono'
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ (fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (p.fee_pos s)]; exact p.fee_top s))

def rawFee (quiet : R) := ∫ s, fee (p.draw s) ∂p.steady quiet

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Conditional information is an additive function of the successive offers. The identity holds pointwise on the iid tape and gives exact linear growth at every block length. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R] [MeasurableSingletonClass R]

variable {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
  (d : Letter N R → D)

abbrev penalty (quiet : R) (n : ℕ) := Report.conditionalInfo (p.experiment b quiet)
  (reportBlock d quiet n) (endpoint N quiet)

def surprise (z : Room N quiet) := bits (p.price b z.1 (firstOffer z))

variable (h : ∀ x y, d x = d y → x.1 = y.1)

include h in
theorem penalty_zero (z : Room N quiet) : p.penalty b d quiet 0 z = 0 := by
  rw [penalty,p.exact_info _ d _ _ h,port_zero,probReal_univ]
  simp [bits]

include h in
theorem penalty_step (n : ℕ) (z : Room N quiet) :
    p.penalty b d quiet (n+1) z = p.surprise b z + p.penalty b d quiet n (more z) := by
  have m : 0 < (p.lane b (more z).1).real (port d (history (more z)) n) :=
    ENNReal.toReal_pos (p.realized b n (more z).1 (more z).2 d h).ne' (measure_ne_top _ _)
  rw [penalty,penalty,p.exact_info _ d _ _ h,p.exact_info _ d _ _ h,
    history_step z,measureReal_def,p.front_price b d h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (p.price_pos _ _ _).le]
  exact Report.bits_mul (p.price_pos _ _ _) m

variable [Fintype D] [Nonempty D]

theorem penalty_int (quiet : R) (n : ℕ) :
    Integrable (p.penalty b d quiet n) (p.experiment b quiet) :=
  (Report.conditional_cost _ (Report.uniform _ _).1).1

omit [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem surprise_int (quiet : R) :
    Integrable (p.surprise b) (p.experiment b quiet) := by
  letI : MeasurableSpace R := ⊤
  letI : MeasurableSingletonClass R := ⟨fun _ => trivial⟩
  have e : p.penalty b Prod.fst quiet 1 = p.surprise b := by
    funext z
    rw [p.penalty_step b Prod.fst (fun _ _ h => h) 0,
      p.penalty_zero b Prod.fst (fun _ _ h => h),add_zero]
  rw [←e]
  exact p.penalty_int b Prod.fst quiet 1

include h in
theorem linear_cost (quiet : R) (n : ℕ) :
    Report.given (p.experiment b quiet) (reportBlock d quiet n) (endpoint N quiet) =
      n * ∫ z, p.surprise b z ∂p.experiment b quiet := by
  induction n with
  | zero =>
    change (∫ z, p.penalty b d quiet 0 z ∂p.experiment b quiet) = _
    simp only [p.penalty_zero b d h,integral_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    let T := p.more_preserving b quiet
    have int := p.penalty_int b d quiet n
    have i := (T.integrable_comp int.aestronglyMeasurable).mpr int
    have e : p.penalty b d quiet (n+1) =
        fun z => p.surprise b z + (p.penalty b d quiet n ∘ more) z :=
      funext (p.penalty_step b d h n)
    change (∫ z, p.penalty b d quiet (n+1) z ∂p.experiment b quiet) = _
    rw [e,integral_add (p.surprise_int b quiet) i]
    have eq := integral_map T.measurable.aemeasurable
      (show AEStronglyMeasurable (p.penalty b d quiet n) ((p.experiment b quiet).map more) by
        rw [T.map_eq]; exact int.aestronglyMeasurable)
    rw [T.map_eq] at eq
    change (∫ z, p.penalty b d quiet n z ∂p.experiment b quiet) = _ at ih
    simp only [Function.comp_apply]
    rw [←eq,ih,Nat.cast_succ]
    ring

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The mass outside the initial state controls the record frequency and the two reserved codes at the original time zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R]

theorem near_home (quiet : R) (E : Set (Stream (Letter N R))) (m : MeasurableSet E) :
    (p.mixture b quiet).real E ≤ (p.lane b (home : Node N quiet)).real E + p.η := by
  let s : Node N quiet := home
  have h := p.base_below b s Eᶜ
  rw [Measure.smul_apply,smul_eq_mul] at h
  have k : p.mark s * (p.lane b s).real Eᶜ ≤ (p.mixture b quiet).real Eᶜ := by
    simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (p.mark_nn _)] using
      ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [measureReal_compl m,measureReal_compl m,probReal_univ,
    probReal_univ] at k
  change _ ≤ (p.lane b s).real E + p.η
  have bound : 1-p.η ≤ p.mark s := p.home_lower
  nlinarith [mul_le_of_le_one_left (measureReal_nonneg (μ := p.lane b s) (s := E))
    (p.mark_small s)]

theorem at_zero (quiet : R) (E : Set (Letter N R)) (m : MeasurableSet E) :
    (p.actual b quiet).μ.real {x | x 0 ∈ E} ≤
      (p.lane b (home : Node N quiet)).real {x | x 0 ∈ E} + p.η := by
  have k : MeasurableSet {x : Stream (Letter N R) | x 0 ∈ E} :=
    (show Measurable (fun x : Stream (Letter N R) => x 0) from measurable_pi_apply _) m
  have e : {x : Path (Letter N R) | x 0 ∈ E} =
      (past ∘ shift ((1:ℕ):ℤ)) ⁻¹' {x | x 0 ∈ E} := by
    ext x
    change x 0 ∈ E ↔ x (-((0:ℕ):ℤ)-1+((1:ℕ):ℤ)) ∈ E
    norm_num
  rw [e,(p.rewind b quiet 1).measureReal_preimage k.nullMeasurableSet]
  exact p.near_home b quiet _ k

theorem gate_mass (quiet : R) : (p.actual b quiet).μ.real {x | (x 0).1 ∈ gate N} ≤
    1/(N:ℝ)+p.η := by
  let E := {z : Letter N R | z.1 ∈ gate N}
  refine (p.at_zero b quiet E (measurable_fst (gate N).measurableSet)).trans ?_
  have eq : {x : Stream (Letter N R) | x 0 ∈ E} = headRaw ⁻¹' {star} := by
    ext x; exact (raw_gate (x 0).1).symm
  rw [eq,measureReal_def,←Measure.map_apply headRaw_m (measurableSet_singleton _),
    p.lane_raw,roll,atoms_one,ENNReal.toReal_ofReal (p.draw_pos _ _).le,
    p.home_normal (a := star) (normal_mem.mpr ⟨0,rfl⟩)]
  exact add_le_add_left (div_le_div_of_nonneg_right (by linarith [p.pos])
    (Nat.cast_nonneg _)) _

variable [MeasurableSingletonClass R]

theorem rare_mass (quiet : R) :
    (p.actual b quiet).μ.real {x | (x 0).2 ≠ quiet} ≤ p.η := by
  let E := {z : Letter N R | z.2 ≠ quiet}
  have me : MeasurableSet E := (Set.to_countable _).measurableSet
  refine (p.at_zero b quiet E me).trans ?_
  have m : MeasurableSet {x : Stream (Letter N R) | x 0 ∈ E} :=
    (show Measurable (fun x : Stream (Letter N R) => x 0) from measurable_pi_apply _) me
  have zero : run (home : Node N quiet) ⁻¹' {x | x 0 ∈ E} = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => h rfl)
  rw [measureReal_def,lane,Measure.map_apply (run_m _) m,zero,measure_empty,ENNReal.toReal_zero,
    zero_add]

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! All future rows at once. A set of at most J futures has common mass strictly greater than 1−τ. Larger finite sets still have a common nonzero component. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R]

theorem rows (quiet : R) (e : 0 < ε) (c : p.limit ≤ 1+ε)
    (m : MonotoneOn p.Ω (Ici 1)) (j : (J:ℝ)/N < 1)
    (large : 1-p.τ < (1-p.η)*(1-(J:ℝ)/N)) :
    Rows (p.actual b quiet) (p.density b quiet) J ε p.τ p.Ω := by
  refine ⟨p.density_m b quiet,fun _ => ENNReal.toReal_nonneg,p.split_density b quiet,?_,?_,?_⟩
  · intro y
    rw [p.row_eq]
    infer_instance
  · intro y
    rw [p.row_eq]
    exact p.row_cost b (inferState (quiet := quiet) y) e c m
  intro F
  let states := F.image (inferState (quiet := quiet))
  have mem (y) (hy : y ∈ F) : inferState (quiet := quiet) y ∈ states :=
    Finset.mem_image_of_mem _ hy
  by_cases f : F.card ≤ J
  · have h : states.card ≤ J := Finset.card_image_le.trans f
    have lo := p.shared_enough b states h
    refine ⟨p.shared b states,?_,p.shared_at_home b states,?_,fun _ => large.trans_le lo⟩
    · intro y hy
      rw [p.row_eq]
      exact p.shared_le b states _ (joint_sub (mem y hy))
    have pos := (mul_pos p.margin (sub_pos.mpr j)).trans_le lo
    exact ENNReal.toReal_pos_iff.mp pos |>.1
  have non : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨μ,sub,ub,pos⟩ := p.bridge_exists b states (non.image _)
  refine ⟨μ,?_,ub,pos,fun h => (f h).elim⟩
  intro y hy
  rw [p.row_eq]
  exact sub _ (mem y hy)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Explicit two-sided raw entropy estimates suffice before fixing the entropy-adjusting bit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]

theorem raw_bounds (quiet : R) :
    (1-p.η) * homeFee N p.η ≤ p.rawFee quiet ∧
    p.rawFee quiet ≤ homeFee N p.η + p.η * Real.log ((N:ℝ)+3) := by
  let a : Node N quiet := home
  let f := fun s : Node N quiet => fee (p.draw s)
  let μ := p.steady quiet
  let L := Real.log ((N:ℝ)+3)
  have nn : 0 ≤ L := Real.log_nonneg (by linarith [p.size])
  have m : MeasurableSet {a} := measurableSet_singleton _
  have i : Integrable f μ := p.fee_int quiet
  have splitting : p.rawFee quiet = p.mark a * homeFee N p.η +
      ∫ s in {a}ᶜ, f s ∂μ := by
    change (∫ s, f s ∂μ) = _
    have e : EqOn f (fun _ => f a) {a} := fun _ h => congrArg f h
    rw [←integral_add_compl m i,setIntegral_congr_fun m e,setIntegral_const,smul_eq_mul,
      show f a = _ from p.home_fee (quiet := quiet)]
    rfl
  have pos : 0 ≤ homeFee N p.η := by
    rw [←p.home_fee (quiet := quiet)]
    exact p.fee_pos _
  have min : 0 ≤ ∫ s in {a}ᶜ, f s ∂μ := integral_nonneg p.fee_pos
  have max : (∫ s in {a}ᶜ, f s ∂μ) ≤ (1-p.mark a) * L := by
    have t := integral_mono (i.integrableOn (s := {a}ᶜ)) (integrable_const L)
      (show f ≤ fun _ => L from p.fee_top)
    rw [setIntegral_const,measureReal_compl m,probReal_univ,smul_eq_mul] at t
    exact t
  rw [splitting]
  constructor
  · exact (mul_le_mul_of_nonneg_right p.home_lower pos).trans (le_add_of_nonneg_right min)
  exact add_le_add (mul_le_of_le_one_left pos (p.mark_small _))
    (max.trans (mul_le_mul_of_nonneg_right (by linarith [p.home_lower (quiet := quiet)]) nn))

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Returning from past order to the original block reports. Reversing the order of the finite observation changes no fibre masses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R] [MeasurableSingletonClass R]

variable {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
  (d : Letter N R → D)

variable [Fintype D] [Nonempty D]
  (B : ∀ n, Report (Path (Letter N R)) (Word D n))
  (showB : ∀ (n : ℕ) x (i : Fin n), B n x i = d (block 0 n x i))

omit [Nonempty D] in
include showB in
theorem reverse_fee (quiet : R) (n : ℕ) :
    Report.H (p.actual b quiet).μ (B n) =
      Report.H (p.experiment b quiet) (reportBlock d quiet n) := by
  let P := (short d n).pull (p.rewind b quiet n).measurable
  have eq (x : Path (Letter N R)) (i : Fin n) : P x i = B n x i.rev := by
    rw [showB]
    exact congrArg d (reverse_at x i)
  have same (x : Path (Letter N R)) : (B n).fibre (B n x) = P.fibre (P x) := by
    ext y
    change B n y = B n x ↔ P y = P x
    constructor
    · intro h
      funext i
      rw [eq,h,eq]
    intro h
    funext i
    simpa only [eq,Fin.rev_rev] using congrFun h i.rev
  have h : Report.H (p.actual b quiet).μ (B n) = Report.H (p.actual b quiet).μ P := by
    unfold Report.H
    exact integral_congr_ae (ae_of_all _ (fun x => by
      rw [Report.info,Report.info,Report.mass,Report.mass,same]))
  rw [h,Report.h_pull (p.rewind b quiet n)]
  exact (Report.h_pull (p.history_law b quiet) (short d n)).symm

include showB in
theorem report_rate (quiet : R) (h : ∀ x y, d x = d y → x.1 = y.1) :
    Tendsto (fun n : ℕ => Report.H (p.actual b quiet).μ (B n) / n)
      atTop (𝓝 (∫ z, p.surprise b z ∂p.experiment b quiet)) := by
  simp only [p.reverse_fee b d B showB]
  exact erase_state _ (endpoint N quiet) (reportBlock d quiet) (p.linear_cost b d h quiet)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The mean conditional information in nats is the mean raw entropy plus an independent bit contribution. The raw stationary state distribution was defined without reference to the bit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

theorem value_one (s : Node N quiet) :
    (∫ u, p.surprise b (s,u) ∂p.noise b quiet) * Real.log 2 =
      fee (p.draw s) + fee b.weight := by
  let k := fun z => bits (p.price b s z)
  have h : Integrable k (p.bid b s) := Integrable.of_finite
  have e := integral_map (show Measurable (fun u : Stream (Token N quiet) =>
      offer s (u 0)) from (offer_m s).comp (measurable_pi_apply _)).aemeasurable
    (show AEStronglyMeasurable k ((p.noise b quiet).map (fun u => offer s (u 0))) from
      (measurable_of_countable _).aestronglyMeasurable)
  rw [p.first_law] at e
  change (∫ u, k (offer s (u 0)) ∂p.noise b quiet) * _ = _
  rw [←e,integral_fintype h]
  simp only [Measure.real,bid,atoms_one,ENNReal.toReal_ofReal (p.price_pos _ _ _).le,
    smul_eq_mul,k,fee_bits]
  exact fee_joint (p.draw_sum s) b.total

theorem value (quiet : R) :
    (∫ z, p.surprise b z ∂p.experiment b quiet) * Real.log 2 =
      p.rawFee quiet + fee b.weight := by
  rw [integral_prod _ (p.surprise_int b quiet),←integral_mul_const]
  simp only [p.value_one]
  rw [integral_add (p.fee_int _) (integrable_const _),integral_const,probReal_univ,
    one_smul]
  rfl

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Selecting the small reset parameter by continuity and obtaining any strictly intermediate bit entropy by the intermediate value theorem. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

open Plan

def twoWeights (t : ℝ) (i : Bit) := if i = 0 then t else 1-t

theorem fee_two (t : ℝ) : fee (twoWeights t) = Real.negMulLog t + Real.negMulLog (1-t) := by
  simp [fee,Fin.sum_univ_two,twoWeights]

theorem bit_choice {t : ℝ} (l : 0 < t) (h : t < Real.log 2) :
    ∃ b : Coin, fee b.weight = t := by
  let f := fun u => fee (twoWeights u)
  have m : Continuous f := by
    simp only [f,fee_two]
    fun_prop
  have z : f 0 = 0 := by simp [f,fee_two]
  have one : f (1/2) = Real.log 2 := by
    unfold f
    rw [fee_two,show (1:ℝ)-1/2 = 1/2 by norm_num]
    simp only [Real.negMulLog_def,one_div,Real.log_inv]
    ring
  have e : t ∈ Icc (f 0) (f (1/2)) := by rw [z,one]; exact ⟨l.le,h.le⟩
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
    m.continuousOn e
  have pos : 0 < v := lt_of_le_of_ne hv.1 (fun bad => by
    rw [←bad,z] at eq
    exact l.ne eq)
  have mx := hv.2
  refine ⟨⟨twoWeights v,fun i => ?_,?_⟩,eq⟩
  · unfold twoWeights
    split <;> linarith
  simp [Fin.sum_univ_two,twoWeights]

theorem tune (s : Settings N J ε τ χ Ω) [NeZero N] :
    ∃ p : Plan N, p.τ = τ ∧ p.Ω = Ω ∧ p.η < τ ∧ p.limit < 1+ε ∧
      1-τ < (1-p.η)*(1-(J:ℝ)/N) ∧
      χ - Real.log 2 < (1-p.η)*homeFee N p.η ∧
      homeFee N p.η + p.η*Real.log ((N:ℝ)+3) < χ := by
  have n : (5:ℝ) ≤ N := by exact_mod_cast s.large
  have pos : 0 < (N:ℝ) := by linarith
  have h : χ - Real.log 2 < Real.log N := by
    have k := s.high
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) pos.ne'] at k
    linarith
  have upper : Tendsto (fun t : ℝ => homeFee N t + t*Real.log ((N:ℝ)+3))
      (𝓝[>] 0) (𝓝 (Real.log N)) := by
    have k : Continuous (fun t => homeFee N t + t*Real.log ((N:ℝ)+3)) :=
      (continuous_fee N).add (continuous_id.mul continuous_const)
    simpa only [ContinuousWithinAt,home_zero N,zero_mul,add_zero] using
      k.continuousWithinAt (s := Ioi 0) (x := 0)
  have lower : Tendsto (fun t : ℝ => (1-t)*homeFee N t)
      (𝓝[>] 0) (𝓝 (Real.log N)) := by
    have k : Continuous (fun t : ℝ => (1-t)*homeFee N t) := by
      exact (continuous_const.sub continuous_id).mul (continuous_fee _)
    simpa only [ContinuousWithinAt,sub_zero,one_mul,home_zero] using k.continuousWithinAt
      (x := 0) (s := Ioi 0)
  have mass : Tendsto (fun t : ℝ => (1-t)*(1-(J:ℝ)/N))
      (𝓝[>] 0) (𝓝 (1-(J:ℝ)/N)) := by
    have k : Continuous (fun t : ℝ => (1-t)*(1-(J:ℝ)/N)) := by fun_prop
    simpa only [ContinuousWithinAt,sub_zero,one_mul] using k.continuousWithinAt (x := 0) (s := Ioi 0)
  have ratio : Tendsto (fun t : ℝ => (N:ℝ)/((N-1)*(1-t)^2))
      (𝓝[>] 0) (𝓝 ((N:ℝ)/(N-1))) := by
    have k : ContinuousAt (fun t : ℝ => (N:ℝ)/((N-1)*(1-t)^2)) 0 := by
      apply ContinuousAt.div
      · exact continuousAt_const
      · fun_prop
      simp only [sub_zero,one_pow,mul_one]
      linarith
    simpa only [ContinuousWithinAt,sub_zero,one_pow,mul_one] using k.continuousWithinAt (s := Ioi 0)
  have weights : 1-τ < 1-(J:ℝ)/N := sub_lt_sub_left (lt_min_iff.mp s.few).1 _
  have close : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < τ ∧ t < 1/4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.tpos),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
      with t ht ht' ht'' using ⟨ht,ht',ht''⟩
  obtain ⟨t,⟨pt,qt,rt⟩,a,b,c,d⟩ := (close.and ((ratio.eventually (gt_mem_nhds s.close)).and
    ((mass.eventually (lt_mem_nhds weights)).and ((lower.eventually (lt_mem_nhds h)).and
      (upper.eventually (gt_mem_nhds s.low)))))).exists
  exact ⟨⟨t,τ,Ω,s.large,pt,rt,s.tpos⟩,rfl,rfl,qt,a,b,c,d⟩

end Record

end CutOverlaps.History.Tail
end

/-! Both entropy rates, evaluated on the original path in nats. No upper or lower entropy approximation is assumed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R] [MeasurableSingletonClass R]

theorem rate (quiet : R) :
    Tendsto (fun n : ℕ => cost (p.actual b quiet) n / n)
      atTop (𝓝 (p.rawFee quiet + fee b.weight)) := by
  have h := p.report_rate b Prod.fst (digits N R) (fun _ _ _ => rfl) quiet
    (fun _ _ e => e)
  have e := h.mul_const (Real.log 2)
  rw [p.value] at e
  simpa only [cost,div_mul_eq_mul_div] using e

theorem full_rate (quiet : R) :
    Tendsto (fun n : ℕ => whole (p.actual b quiet) n / n)
      atTop (𝓝 (p.rawFee quiet + fee b.weight)) := by
  letI : Nonempty R := ⟨quiet⟩
  have h := p.report_rate b id (Scheme.raw (Letter N R)) (fun _ _ _ => rfl) quiet
    (fun _ _ e => congrArg Prod.fst e)
  have e := h.mul_const (Real.log 2)
  rw [p.value] at e
  simpa only [whole,div_mul_eq_mul_div] using e

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The record lemma of Section 2.15, on the original two-sided path and at exactly the requested entropy. The construction uses a unary writing counter, two iterated couplings and a countable endpoint estimate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (quiet : R)

theorem build (s : Settings N J ε τ χ Ω) : Nonempty (Output quiet N J ε τ χ Ω) := by
  letI : NeZero N := ⟨by have := s.large; omega⟩
  obtain ⟨p,t,phi,sm,lim,mass,lo,hi⟩ := tune s
  have bars := p.raw_bounds quiet
  have low : 0 < χ - p.rawFee quiet := sub_pos.mpr (bars.2.trans_lt hi)
  have high : χ - p.rawFee quiet < Real.log 2 := by
    linarith only [lo.trans_le bars.1]
  obtain ⟨b,eq⟩ := bit_choice low high
  have sum : p.rawFee quiet + fee b.weight = χ := by rw [eq,add_sub_cancel]
  have mono : MonotoneOn p.Ω (Ici 1) := phi.symm ▸ s.mono
  have enough := p.rows b quiet s.epos lim.le mono (lt_min_iff.mp s.few).2 (by rwa [t])
  rw [t,phi] at enough
  refine ⟨{
    P := gate N
    two := gate_size N
    p := p.actual b quiet
    iid := p.iid b quiet
    allowed := p.legal_all b quiet
    full := fun n w h => p.full b n w h
    gate := (p.gate_mass b quiet).trans (add_le_add_right sm.le _)
    rare := (p.rare_mass b quiet).trans_lt sm
    rate := ?_
    joint_rate := ?_
    read := Plan.recordAt quiet
    known := Plan.record_m
    decode := p.read_eq b quiet
    g := p.density b quiet
    rows := enough
  }⟩
  · simpa only [sum] using p.rate b quiet
  simpa only [sum] using p.full_rate b quiet

end Record

end CutOverlaps.History.Tail
end
