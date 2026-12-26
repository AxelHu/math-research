import CutOverlaps.BorderRecordLaw

/-! Past components for each possible initial raw digit. The bit is averaged inside the component, so the probability and overlap estimates do not depend on its entropy. -/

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

def branch (s : Node N quiet) (a : Raw N) :=
  blend b.weight (fun i => p.arm b s (a,i))

instance branch_prob (s : Node N quiet) (a : Raw N) :
    IsProbabilityMeasure (p.branch b s a) :=
  blend_prob (fun i => (b.positive i).le) (b.total ▸ hasSum_fintype b.weight)

theorem raw_split (s : Node N quiet) : p.lane b s = blend (p.draw s) (p.branch b s) := by
  ext U hU
  rw [p.lane_split,blend_apply _ _ hU,blend_apply _ _ hU,tsum_fintype,Fintype.sum_prod_type,
    tsum_fintype]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [branch,blend_apply _ _ hU,tsum_fintype,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [price,ENNReal.ofReal_mul (p.draw_pos _ _).le,mul_assoc])

theorem safe_branch {s : Node N quiet} {a} (h : a ∈ safe s) :
    p.branch b s a = p.branch b (home : Node N quiet) a := by
  have h₀ : a ∈ safe (home : Node N quiet) := by
    rw [show safe (home : Node N quiet) = normal N from safe_home 0]
    exact (Finset.mem_erase.mp h).2
  simp only [branch,arm,label,(reset h).1,(reset h).2,(reset h₀).1,(reset h₀).2]

def headRaw (x : Stream (Letter N R)) : Raw N := raw (x 0).1

omit [Fintype R] [NeZero N] in
theorem headRaw_m : Measurable (headRaw (N := N) (R := R)) :=
  (measurable_of_countable raw).comp (measurable_fst.comp (measurable_pi_apply 0))

theorem branch_raw (s : Node N quiet) (a : Raw N) :
    ∀ᵐ x ∂p.branch b s a, headRaw x = a := by
  rw [branch,blend_ae b.positive]
  intro i
  have m : MeasurableSet {x : Stream (Letter N R) | headRaw x = a} :=
    measurableSet_eq_fun headRaw_m measurable_const
  apply (ae_map_iff (push_m _).aemeasurable m).mpr
  refine ae_of_all _ (fun x => ?_)
  change raw (pack N (a,i)) = _
  rw [raw,Equiv.symm_apply_apply]

theorem exclude_raw (s : Node N quiet) (a : Raw N) {U : Set (Stream (Letter N R))}
    (h : ∀ x ∈ U, headRaw x ≠ a) : p.branch b s a U = 0 := by
  apply measure_mono_null (show U ⊆ {x | headRaw x ≠ a} from fun x hx => h x hx)
  exact p.branch_raw b s a

theorem lane_raw (s : Node N quiet) : (p.lane b s).map headRaw = p.roll s := by
  rw [p.raw_split,blend_map _ _ headRaw_m]
  refine congrArg (blend (p.draw s)) (funext (fun a => ?_))
  rw [Measure.map_congr (p.branch_raw b s a),Measure.map_const,measure_univ,one_smul]

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Every row has finite domination by the true past marginal. The bound is the reciprocal of the mass of the recovered state. -/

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

theorem base_below (s : Node N quiet) :
    ENNReal.ofReal (p.mark s) • p.lane b s ≤ p.mixture b quiet := by
  refine Measure.le_iff.mpr (fun U hU => ?_)
  rw [Measure.smul_apply,smul_eq_mul,mixture,blend_apply _ _ hU]
  exact ENNReal.le_tsum s

theorem lane_below (s : Node N quiet) :
    p.lane b s ≤ ENNReal.ofReal (1/p.mark s) • p.mixture b quiet := by
  intro U
  rw [Measure.smul_apply,smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right (p.base_below b s U) _)
  rw [Measure.smul_apply,smul_eq_mul,←mul_assoc,
    ←ENNReal.ofReal_mul (div_nonneg zero_le_one (p.mark_nn _)),
    div_mul_cancel₀ _ (p.mark_pos _).ne',ENNReal.ofReal_one,one_mul]

theorem lane_ac (s : Node N quiet) : p.lane b s ≪ p.mixture b quiet :=
  Measure.absolutelyContinuous_of_le_smul (p.lane_below b s)

def ratio (s : Node N quiet) (x : Stream (Letter N R)) :=
  ((p.lane b s).rnDeriv (p.mixture b quiet) x).toReal

theorem ratio_m (s : Node N quiet) : Measurable (p.ratio b s) :=
  ((p.lane b s).measurable_rnDeriv _).ennreal_toReal

theorem ratio_bound (s : Node N quiet) :
    ∀ᵐ x ∂p.lane b s, p.ratio b s x ≤ 1/p.mark s :=
  (p.lane_ac b s).ae_le (Touch.bound (div_nonneg zero_le_one (p.mark_nn _))
    (p.lane_below b s))

theorem ratio_density (s : Node N quiet) : p.lane b s =
    (p.mixture b quiet).withDensity (fun x => ENNReal.ofReal (p.ratio b s x)) := by
  have e : (fun x => ENNReal.ofReal (p.ratio b s x)) =ᶠ[ae (p.mixture b quiet)]
      (p.lane b s).rnDeriv (p.mixture b quiet) := by
    filter_upwards [(p.lane b s).rnDeriv_lt_top (p.mixture b quiet)] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [withDensity_congr_ae e,Measure.withDensity_rnDeriv_eq _ _ (p.lane_ac b s)]

theorem inject_row (quiet : R) : p.splitLaw b quiet =
    ((p.noise b quiet).prod (p.splitLaw b quiet).snd).map
      (fun z => (run (inferState (quiet := quiet) z.2) z.1,z.2)) := by
  have m : Measurable (fun z : Stream (Token N quiet) × Stream (Letter N R) =>
      (run (inferState (quiet := quiet) z.2) z.1,z.2)) :=
    (run_pair_m.comp ((infer_m.comp measurable_snd).prodMk measurable_fst)).prodMk measurable_snd
  rw [p.marginal_future]
  have a := Measure.map_prod_map (p.noise b quiet) (p.noise b quiet) measurable_id view_m
  rw [Measure.map_id] at a
  rw [a,Measure.map_map m (measurable_id.prodMap view_m),p.cut_pair]
  apply Measure.map_congr
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := p.noise b quiet)).ae
    (p.recover_state b quiet)] with z hz
  change (run (initial z.2) z.1,view z.2) =
    (run (inferState (quiet := quiet) (view z.2)) z.1,view z.2)
  rw [hz]

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! A stationary skew product in the direction towards negative time. The first coordinate is the boundary state and the remaining coordinates form a fresh iid tape. -/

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

abbrev Room (N : ℕ) [NeZero N] (quiet : R) :=
  Node N quiet × Stream (Token N quiet)

abbrev experiment (quiet : R) := (p.steady quiet).prod (p.noise b quiet)

def more (z : Room N quiet) : Room N quiet := (go z.1 (z.2 0).1,Tape.drop z.2)
def firstOffer (z : Room N quiet) := offer z.1 (z.2 0)
def history (z : Room N quiet) := run z.1 z.2

theorem more_preserving (quiet : R) : MeasurePreserving more
    (p.experiment b quiet) (p.experiment b quiet) := by
  have g : MeasurePreserving (fun z : Node N quiet × Fly N quiet => go z.1 z.2)
      ((p.steady quiet).prod (p.table quiet)) (p.steady quiet) :=
    ⟨go_m measurable_fst measurable_snd,(p.steady_step quiet).symm⟩
  have t : MeasurePreserving (Prod.fst (α := Fly N quiet) (β := Bit))
      (p.seed b quiet) (p.table quiet) := measurePreserving_fst
  have update := g.comp ((MeasurePreserving.id _).prod t)
  have sep : MeasurePreserving Tape.split (p.noise b quiet)
      ((p.seed b quiet).prod (p.noise b quiet)) := ⟨Tape.split_m,Tape.separate _⟩
  exact (update.prod (MeasurePreserving.id (p.noise b quiet))).comp
    (((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id _).prod sep))

theorem first_law (s : Node N quiet) :
    (p.noise b quiet).map (fun u => offer s (u 0)) = p.bid b s := by
  change (p.noise b quiet).map (offer s ∘ (fun u => u 0)) = _
  rw [←Measure.map_map (offer_m s)
    (show Measurable (fun u : Stream (Token N quiet) => u 0) from measurable_pi_apply _),noise,Tape.law,
    Measure.infinitePi_map_eval,p.offer_law]

variable [MeasurableSpace R]

theorem history_m : Measurable (history (N := N) (quiet := quiet)) := run_pair_m

theorem history_law (quiet : R) : MeasurePreserving history (p.experiment b quiet)
    (p.mixture b quiet) := by
  refine ⟨history_m,?_⟩
  rw [experiment,p.expand,atoms,blend_prod,blend_map _ _ history_m]
  simp only [Measure.dirac_prod,Measure.map_map history_m measurable_prodMk_left]
  rfl

omit [MeasurableSpace R] in
theorem history_step (z : Room N quiet) :
    history z = push (label z.1 (firstOffer z)) (history (more z)) :=
  run_unfold _ _

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Common submeasures for finite families. Shared reset symbols give the quantitative bound, while the repeated reserved symbol handles families of arbitrary size. -/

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

def shared (F : Finset (Node N quiet)) :=
  ∑ a ∈ jointSafe F, ENNReal.ofReal ((1-p.η)/N) • p.branch b (home : Node N quiet) a

theorem shared_le (F : Finset (Node N quiet)) (s : Node N quiet)
    (h : jointSafe F ⊆ safe s) : p.shared b F ≤ p.lane b s := by
  refine Measure.le_iff.mpr fun U hU => ?_
  rw [shared,Measure.finset_sum_apply,p.raw_split,blend_apply _ _ hU,tsum_fintype]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (jointSafe F)))
  refine Finset.sum_le_sum (fun a ha => ?_)
  rw [Measure.smul_apply,smul_eq_mul,p.safe_branch b (h ha)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (p.lower (h ha))) _

theorem shared_at_home (F : Finset (Node N quiet)) : p.shared b F univ ≤ 1 := by
  have e : jointSafe F ⊆ safe (home : Node N quiet) := by
    rw [show safe (home : Node N quiet) = normal N from safe_home 0]
    exact Finset.sdiff_subset
  exact (p.shared_le b F _ e univ).trans_eq measure_univ

theorem shared_mass (F : Finset (Node N quiet)) :
    (p.shared b F).real univ = (jointSafe F).card * ((1-p.η)/N) := by
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [Measure.real,shared,Measure.finset_sum_apply,Measure.smul_apply,
    smul_eq_mul,measure_univ,mul_one,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal (div_pos p.margin pos).le]

theorem shared_enough (F : Finset (Node N quiet)) (j : F.card ≤ J) :
    (1-p.η)*(1-(J:ℝ)/N) ≤ (p.shared b F).real univ := by
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have l : (N:ℝ)-J ≤ (jointSafe F).card := by
    have h := joint_lo F
    apply sub_le_iff_le_add.mpr
    exact_mod_cast show N ≤ (jointSafe F).card + J by omega
  rw [p.shared_mass]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (div_pos p.margin pos).le)
  apply le_of_eq
  field_simp

theorem bridge_exists (F : Finset (Node N quiet)) (h : F.Nonempty) :
    ∃ m : Measure (Stream (Letter N R)), (∀ s ∈ F, m ≤ p.lane b s) ∧
      m univ ≤ 1 ∧ 0 < m univ := by
  let n := F.sup depth + 1
  obtain ⟨s,hs,small⟩ := F.exists_min_image (p.credit b n) h
  let m := ENNReal.ofReal (p.credit b n s) • p.bridge b quiet n
  have sub : ∀ t ∈ F, m ≤ p.lane b t := by
    intro t ht U
    have l : depth t < n := Nat.lt_succ_of_le (Finset.le_sup ht)
    refine le_trans ?_ (p.bridge_dom b n t (.inr l) U)
    simp only [m,Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (small t ht)) _
  refine ⟨m,sub,(sub s hs univ).trans_eq measure_univ,?_⟩
  unfold m
  rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.ofReal_pos.mpr (p.credit_pos _ _ _)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The stationary factor has reverse cut domination. One jointly measurable likelihood ratio represents all its conditional past laws, including on exceptional future inputs. -/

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

def density (quiet : R) (z : Pair N R) :=
  p.ratio b (inferState (quiet := quiet) z.2) z.1

theorem density_m (quiet : R) : Measurable (p.density b quiet) := by
  have m : Measurable (fun z : Stream (Letter N R) × Node N quiet => p.ratio b z.2 z.1) :=
    measurable_from_prod_countable_left (fun s => p.ratio_m b s)
  exact m.comp (measurable_fst.prodMk (infer_m.comp measurable_snd))

theorem split_density (quiet : R) : p.splitLaw b quiet =
    ((p.splitLaw b quiet).fst.prod (p.splitLaw b quiet).snd).withDensity
      (fun z => ENNReal.ofReal (p.density b quiet z)) := by
  conv_lhs => rw [p.inject_row]
  rw [p.marginal_past]
  refine density_from_rows (p.noise b quiet) (p.mixture b quiet) (p.splitLaw b quiet).snd
    (fun z => run (inferState (quiet := quiet) z.2) z.1)
    (run_pair_m.comp ((infer_m.comp measurable_snd).prodMk measurable_fst))
    _ (p.density_m b quiet).ennreal_ofReal (fun y => ?_)
  exact p.ratio_density b (inferState y)

def actual (quiet : R) : Junction.Law (Letter N R) where
  μ := p.process b quiet
  erg := p.ergodic b quiet
  ac := by
    apply ac_of_pair
    change p.splitLaw b quiet ≪ (p.splitLaw b quiet).fst.prod (p.splitLaw b quiet).snd
    conv_lhs => rw [p.split_density]
    exact withDensity_absolutelyContinuous _ _

def iid (quiet : R) : Factor (p.actual b quiet) where
  Seed := Token N quiet
  draw := p.seed b quiet
  showPath := display
  realization := p.iid_map b quiet
  shift_eq := display_move 1

theorem row_eq (quiet : R) (y : Stream (Letter N R)) :
    row (p.actual b quiet) (p.density b quiet) y =
      p.lane b (inferState (quiet := quiet) y) := by
  unfold row
  change (p.splitLaw b quiet).fst.withDensity _ = _
  rw [p.marginal_past]
  exact (p.ratio_density b (inferState (quiet := quiet) y)).symm

variable [MeasurableSingletonClass R]

theorem read_eq (quiet : R) : ∀ᵐ x ∂(p.actual b quiet).μ, ∀ k : ℤ,
    (x k).2 = recordAt quiet (fun i => (x (k+i)).1) := by
  have m : MeasurableSet {x : Path (Letter N R) | ∀ k : ℤ,
      (x k).2 = recordAt quiet (fun i => (x (k+i)).1)} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun
      (measurable_snd.comp (measurable_pi_apply k))
      (record_m.comp (measurable_pi_lambda _ (fun _ => measurable_fst.comp
        (measurable_pi_apply _))))
  exact (ae_map_iff display_m.aemeasurable m).mpr (p.display_read b quiet)

theorem legal_all (quiet : R) : ∀ᵐ x ∂(p.actual b quiet).μ, ∀ k, legal quiet (gate N) (x k) := by
  have m : MeasurableSet {x : Path (Letter N R) | ∀ k, legal quiet (gate N) (x k)} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro k
    change MeasurableSet ((fun x : Path (Letter N R) => x k) ⁻¹'
      {a : Letter N R | legal quiet (gate N) a})
    exact (measurable_pi_apply k) (Set.to_countable _).measurableSet
  exact (ae_map_iff display_m.aemeasurable m).mpr (ae_of_all _ display_allowed)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Uniform comparison on reset branches and at the empty writing state. The estimate is independent of the record alphabet and bit law. -/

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

def limit := (N:ℝ) / ((N-1)*(1-p.η)^2)

omit [NeZero N] in
include p in
theorem size : (5 : ℝ) ≤ N := by exact_mod_cast p.large

omit [NeZero N] in
theorem limit_pos : 0 < p.limit := by
  have h : 0 < (N:ℝ)-1 := by linarith [p.size]
  exact div_pos (by linarith [p.size]) (mul_pos h (pow_pos p.margin _))

omit [NeZero N] in
theorem home_limit : 1/(1-p.η) ≤ p.limit := by
  have n : 0 < (N:ℝ)-1 := by linarith [p.size]
  rw [limit,div_le_div_iff₀ p.margin (mul_pos n (pow_pos p.margin _))]
  have h : ((N:ℝ)-1)*(1-p.η) ≤ N := by
    nlinarith [mul_pos n p.pos]
  convert mul_le_mul_of_nonneg_right h p.margin.le using 1
  ring

variable [Fintype R]

theorem coeff {s : Node N quiet} {a} (h : a ∈ safe s) :
    p.draw s a ≤ p.limit * (p.mark (home : Node N quiet) * p.draw (home : Node N quiet) a) := by
  have l := p.upper h
  have posN : 0 < (N:ℝ) := by linarith [p.size]
  have posM : 0 < (N:ℝ)-1 := by linarith [p.size]
  rw [p.home_normal (Finset.mem_erase.mp h).2]
  refine l.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right p.home_lower (div_pos p.margin posN).le) p.limit_pos.le))
  apply le_of_eq
  rw [limit]
  have margin := p.margin
  field_simp

variable [MeasurableSpace R] (b : Coin)

theorem safe_dom (s : Node N quiet) (U : Set (Stream (Letter N R))) (m : MeasurableSet U)
    (h : ∀ x ∈ U, headRaw x ∈ safe s) :
    p.lane b s U ≤ ENNReal.ofReal p.limit * p.mixture b quiet U := by
  refine le_trans ?_ (mul_le_mul_right (p.base_below b (home : Node N quiet) U) _)
  rw [Measure.smul_apply,smul_eq_mul,p.raw_split,p.raw_split,
    blend_apply _ _ m,blend_apply _ _ m,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun a => ?_)
  by_cases e : a ∈ safe s
  · rw [p.safe_branch b e,←mul_assoc (ENNReal.ofReal (p.mark _)),←mul_assoc,
      ←ENNReal.ofReal_mul (p.mark_nn _),←ENNReal.ofReal_mul p.limit_pos.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (p.coeff e)) _
  rw [p.exclude_raw b s a (fun x hx eq => e (eq ▸ h x hx)),mul_zero]
  exact zero_le _

theorem safe_bound (s : Node N quiet) :
    ∀ᵐ x ∂p.lane b s, headRaw x ∈ safe s → p.ratio b s x ≤ p.limit := by
  have m : MeasurableSet {x : Stream (Letter N R) | headRaw x ∈ safe s} :=
    headRaw_m (safe s).measurableSet
  exact bound_on (p.lane_ac b s) m p.limit_pos.le
    (fun U m sub => p.safe_dom b s U m (fun _ hx => sub hx))

theorem base_bound : ∀ᵐ x ∂p.lane b (home : Node N quiet),
    p.ratio b (home : Node N quiet) x ≤ p.limit := by
  filter_upwards [p.ratio_bound b (home : Node N quiet)] with x hx
  exact hx.trans ((one_div_le_one_div_of_le p.margin p.home_lower).trans p.home_limit)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The actual mass of the pair of reports factors into a state atom and the conditional finite word mass. The observed letter can be the digit alone or the full letter. -/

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

omit [NeZero N] [MeasurableSingletonClass D] in
theorem short_m (n : ℕ) :
    Measurable (fun x : Stream (Letter N R) => fun i : Fin n => d (x i)) :=
  measurable_pi_lambda _ (fun _ => (measurable_of_countable d).comp (measurable_pi_apply _))

def short (n : ℕ) : Report (Stream (Letter N R)) (Word D n) := Report.point (short_m d n)

def reportBlock (quiet : R) (n : ℕ) : Report (Room N quiet) (Word D n) :=
  (short d n).pull history_m

def endpoint (N : ℕ) [NeZero N] (quiet : R) : Report (Room N quiet) (Node N quiet) :=
  Report.point measurable_fst

omit [NeZero N] in
theorem agree_iff (n : ℕ) (x y : Stream (Letter N R)) :
    short d n y = short d n x ↔ y ∈ port d x n := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  intro h
  funext i
  exact h i i.isLt

omit [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem endpoint_mass (s : Node N quiet) :
    Report.mass (p.experiment b quiet) (endpoint N quiet) s = p.mark s := by
  change ((p.steady quiet).prod (p.noise b quiet)).real (Prod.fst ⁻¹' {s}) = _
  exact (measurePreserving_fst.measureReal_preimage
    (measurableSet_singleton s).nullMeasurableSet)

theorem event_mass (n : ℕ) (z : Room N quiet) :
    Report.mass (p.experiment b quiet) ((reportBlock d quiet n).pair (endpoint N quiet))
      ((reportBlock d quiet n).pair (endpoint N quiet) z) =
      p.mark z.1 * (p.lane b z.1).real (port d (history z) n) := by
  have e : ((reportBlock d quiet n).pair (endpoint N quiet)).fibre
      ((reportBlock d quiet n).pair (endpoint N quiet) z) =
      {z.1} ×ˢ (run z.1 ⁻¹' port d (history z) n) := by
    ext y
    change (short d n (history y),y.1) = (short d n (history z),z.1) ↔
      y.1 = z.1 ∧ run z.1 y.2 ∈ port d (history z) n
    rw [Prod.mk.injEq,agree_iff,and_comm]
    apply and_congr_right
    intro hy
    unfold history
    rw [hy]
  rw [Report.mass,e,measureReal_def,experiment,Measure.prod_prod,ENNReal.toReal_mul,
    mark,lane,measureReal_def,measureReal_def,Measure.map_apply (run_m _) (port_m _ _ _)]

theorem exact_info (n : ℕ) (z : Room N quiet)
    (h : ∀ x y, d x = d y → x.1 = y.1) :
    Report.conditionalInfo (p.experiment b quiet) (reportBlock d quiet n)
      (endpoint N quiet) z = bits ((p.lane b z.1).real (port d (history z) n)) := by
  have pos : 0 < (p.lane b z.1).real (port d (history z) n) :=
    ENNReal.toReal_pos (p.realized b n z.1 z.2 d h).ne' (measure_ne_top _ _)
  rw [Report.conditionalInfo,Report.info,Report.info,p.event_mass,p.endpoint_mass,
    Report.bits_mul (p.mark_pos _) pos]
  change _ - bits (p.mark z.1) = _
  ring

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Every allowed finite word has positive probability in the original forward-time path. -/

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

theorem past_law (quiet : R) :
    MeasurePreserving past (p.actual b quiet).μ (p.mixture b quiet) := by
  refine ⟨past_m,?_⟩
  rw [←p.marginal_past,Measure.fst,splitLaw,
    Measure.map_map measurable_fst (CommonStates.Process.m_cut _)]
  rfl

theorem rewind (quiet : R) (n : ℕ) : MeasurePreserving (past ∘ shift (n:ℤ))
    (p.actual b quiet).μ (p.mixture b quiet) :=
  (p.past_law b quiet).comp ((p.actual b quiet).moves n)

omit [Fintype R] [MeasurableSpace R] [NeZero N] in
theorem reverse_at {A : Type*} {n : ℕ} (x : Path A) (i : Fin n) :
    past (shift n x) i.val = block 0 n x i.rev := by
  change x (-(i.val:ℤ)-1+n) = x ((0:ℕ)+(i.rev.val:ℤ))
  simp only [Fin.val_rev]
  congr 1
  omega

variable [MeasurableSingletonClass R]

theorem front_pos (n : ℕ) (x : Stream (Letter N R))
    (h : ∀ i < n, legal quiet (gate N) (x i)) :
    0 < p.mixture b quiet (front x n) := by
  obtain ⟨w,hw⟩ := p.loaded b n x h
  apply lt_of_lt_of_le _ (p.base_below b (.read w) _)
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (p.mark_pos _)).ne' hw.ne'

theorem full (n : ℕ) (w : Word (Letter N R) n) (h : ∀ i, legal quiet (gate N) (w i)) :
    0 < (p.actual b quiet).μ {x | block 0 n x = w} := by
  let y : Stream (Letter N R) := fun i => if e : i < n then w (Fin.rev ⟨i,e⟩) else (0,quiet)
  have m : ∀ i < n, legal quiet (gate N) (y i) := by
    intro i hi
    simp only [y,dif_pos hi]
    exact h _
  have a := p.front_pos b n y m
  rw [←(p.rewind b quiet n).measure_preimage (front_m _ _).nullMeasurableSet] at a
  apply a.trans_le
  apply measure_mono
  intro x hx
  funext i
  have e := hx i.rev.val i.rev.isLt
  change past (shift n x) i.rev.val = y i.rev.val at e
  rw [reverse_at] at e
  simp only [y,dif_pos i.rev.isLt,Fin.rev_rev] at e
  change block 0 n x i = w i.rev.rev at e
  rwa [Fin.rev_rev] at e

end Plan

end Record

end CutOverlaps.History.Tail
end
