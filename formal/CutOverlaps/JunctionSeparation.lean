import CutOverlaps.JunctionSupport
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! An injective list of positive outcomes pays the logarithm of its size under uniform resampling. The likelihoods are those of the original law, not a conditioned entropy. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction
namespace Peel
variable {I J : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Countable J] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure I} [IsProbabilityMeasure ν]
  {R : Report X J}

theorem injection (u : ∀ i, ν.real {i} = (Fintype.card I:ℝ)⁻¹) (f : I → X)
    (h : Function.Injective (fun i => R (f i)))
    (pos : ∀ i, 0 < Report.mass μ R (R (f i))) :
    Real.log (Fintype.card I) / Real.log 2 ≤ ∫ i, Report.info μ R (f i) ∂ν := by
  let a := (Fintype.card I:ℝ)
  have pa : 0 < a := by unfold a; positivity
  let q := fun i => Report.mass μ R (R (f i))
  have one : ∑ i, q i ≤ 1 := by
    have b := (Report.total μ R).summable.sum_le_tsum
      (Finset.univ.image (fun i => R (f i))) (fun _ _ => Report.nn _ _ _)
    rw [Finset.sum_image h.injOn,(Report.total μ R).tsum_eq] at b
    exact b
  have mass : ∑ _ : I, a⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ pa.ne']
  have l := gibbs_row Finset.univ (w := fun _ : I => a⁻¹)
    (fun _ _ => (inv_pos.mpr pa).le) mass (fun i _ => (pos i).le) one (fun i _ _ => pos i)
  rw [←Finset.sum_mul,mass,one_mul] at l
  simp only [bits,Real.log_inv,neg_neg,Real.log_one,neg_zero,zero_div,sub_zero] at l
  rw [integral_fintype Integrable.of_finite]
  simp only [u,smul_eq_mul]
  exact l

omit [MeasurableSingletonClass I] in
theorem each (u : ∀ i, ν.real {i} = (Fintype.card I:ℝ)⁻¹)
    {P : I → Prop} (h : ∀ᵐ i ∂ν, P i) : ∀ i, P i := by
  intro i
  have pos : ν {i} ≠ 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).not.mp
    (by rw [u]; positivity)
  obtain ⟨j,rfl,a⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos (ae_restrict_of_ae h)
  exact a

theorem resample {ρ : Measure Y} [IsProbabilityMeasure ρ] (f : Y → X)
    (u : ∀ i, ν.real {i} = (Fintype.card I:ℝ)⁻¹)
    {g : Y × I → Y} (mp : MeasurePreserving g (ρ.prod ν) ρ)
    (squareCost : Integrable (fun y => Report.info μ R (f y)) ρ)
    (pos : ∀ᵐ y ∂ρ, 0 < Report.mass μ R (R (f y)))
    (inj : ∀ᵐ y ∂ρ, Function.Injective (fun i => R (f (g (y,i))))) :
    Real.log (Fintype.card I) / Real.log 2 ≤ ∫ y, Report.info μ R (f y) ∂ρ := by
  let L := fun y => Report.info μ R (f y)
  have it : Integrable (fun z => L (g z)) (ρ.prod ν) := mp.integrable_comp_of_integrable squareCost
  have eq : (∫ z, L (g z) ∂ρ.prod ν) = ∫ y, L y ∂ρ := by
    have hm : AEStronglyMeasurable L ((ρ.prod ν).map g) := by
      rw [mp.map_eq]
      exact squareCost.aestronglyMeasurable
    rw [←integral_map mp.measurable.aemeasurable hm,mp.map_eq]
  rw [integral_prod _ it] at eq
  refine le_trans ?_ eq.le
  have h := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae pos)
  refine le_trans (le_of_eq (by simp : Real.log (Fintype.card I) / Real.log 2 =
      ∫ _ : Y, Real.log (Fintype.card I) / Real.log 2 ∂ρ))
    (integral_mono_ae (integrable_const _) it.integral_prod_left ?_)
  filter_upwards [h,inj] with y hy hi
  exact injection u (fun i => f (g (y,i))) hi (each u hy)

end Peel

end CutOverlaps.History.Tail
end

/-! Ordinary quotient-map speed on a full carrier, without requiring the common state to be trivial. The finite raw word pays for every exact report. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Junction.Similarities
namespace Peel
variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace A] [MeasurableSpace E] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
  {p : Law A} {S : Similarities A E} {V : Submodule ℝ E}

theorem paid (p : Law A) (S : Similarities A E) (V : Submodule ℝ E) (n : ℕ) :
    Report.FiniteCost p.μ (S.observable p V n) := by
  refine (Report.finer (Y := S.observable p V n) (Report.uniform p.μ (Scheme.raw A n)).1 ?_).1
  refine ae_of_all _ fun x => ae_of_all _ fun y h => ?_
  apply congrArg (S.select (S.carrier p) V)
  exact (Scheme.letters n y).symm.trans
    ((congrArg List.ofFn (show block 0 n y = block 0 n x from h)).trans (Scheme.letters n x))

theorem subadditive (full : S.carrier p = ⊤) (v : S.stable p V) : Subadditive (S.entropy p V) := by
  intro n m
  have c := Report.combined (paid p S V n)
    (Report.cost_pull (p.moves n) (paid p S V m))
  have a : Report.H p.μ (S.observable p V (n+m)) ≤ Report.H p.μ (S.observable p V n) +
      Report.H p.μ (S.observable p V m) := by
    rw [←Report.h_pull (p.moves n) (S.observable p V m)]
    refine le_trans (Report.finer c.1 ?_).2 c.2
    refine ae_of_all _ fun x => ae_of_all _ fun y e => ?_
    rw [S.observe_eq,chunk_add,chunk_add]
    intro z hz
    have l := (S.observe_eq p V m (shift n y) (shift n x)).mp (congrArg Prod.snd e) z hz
    have r := (S.observe_eq p V n y x).mp (congrArg Prod.fst e)
      (points S.f (chunk m (shift n x)) z) (by rw [full]; exact AffineSubspace.mem_top _ _ _)
    have a := V.add_mem (IntegrableWords.project_word v (chunk n y) l) r
    rw [sub_add_sub_cancel] at a
    unfold points
    rw [move_append,move_append]
    exact a
  unfold Similarities.entropy
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right a log_two_pos.le

theorem speed (full : S.carrier p = ⊤) (v : S.stable p V) :
    Tendsto (fun n : ℕ => S.entropy p V n / n) atTop (𝓝 (S.speed p V)) := by
  have l := (subadditive full v).tendsto_lim (IntegrableWords.bounded_below p S V)
  rw [Similarities.speed,l.limUnder_eq]
  exact l

theorem lower (full : S.carrier p = ⊤) (v : S.stable p V)
    {c : ℝ} (h : ∀ n : ℕ, 0 < n → c * n ≤ S.entropy p V n) : c ≤ S.speed p V := by
  apply ge_of_tendsto (speed full v)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (h n hn)

end Peel

end CutOverlaps.History.Tail
end

/-! Identify the canonical greatest common state from the similarity theorem with the decoded group vertex, by an injective relabelling. The identification holds at every prescribed time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

open CommonStates.Readout

def input : Measure (t.Source n b) := w.chain.law.prod (Ink.law (t.radius n) b)

instance input_prob : IsProbabilityMeasure w.input := by rw [input]; infer_instance

theorem true_output : MeasurePreserving (t.output n d.label) w.input (w.process d).μ :=
  ⟨t.output_m _ _,rfl⟩

theorem state_law : MeasurePreserving Prod.fst w.input w.chain.law := measurePreserving_fst

theorem input_edges : ∀ᵐ z ∂w.input, ∀ k, t.edge (z.1 k) (z.1 (k+1)) :=
  w.state_law.quasiMeasurePreserving.ae
    (w.chain.legal.mono fun _ h k => (w.jump_edge _ _).mp (h k))

structure Names where
  idx : ℕ → ℕ
  injective : Function.Injective idx
  read : ∀ᵐ z ∂(w.mixture d).p, (w.process d).left z.1 = idx ((w.mixture d).L z.1)

private theorem left_eq {μ ν : Measure (X × Y)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ = ν) : (greatest μ).left = (greatest ν).left := by
  subst ν
  rfl

theorem numbering : Nonempty (w.Names d) := by
  obtain ⟨c,inj,h⟩ := (w.mixture d).canonical
  have eq : (w.process d).left = (greatest (w.mixture d).p).left := left_eq (w.process_pair d)
  exact ⟨⟨c,inj,h.mono fun z hz => (congrFun eq z.1).trans hz.1⟩⟩

def names := (w.numbering d).some

namespace Names
variable {w d} (c : w.Names d)

theorem piece : ∀ᵐ z ∂(w.piece d i).joint, (w.process d).left z.1 = c.idx i := by
  filter_upwards [(w.mixture d).ae_on i c.read,(w.mixture d).located i] with z hz hl
  exact hz.trans (congrArg c.idx hl.1)

theorem state : ∀ᵐ z ∂w.input, (w.process d).state (t.output n d.label z) = c.idx (z.1 0) := by
  have first : ∀ᵐ x ∂(w.process d).μ, (w.process d).state x =
      c.idx ((w.mixture d).L (Junction.past x)) := by
    have h := c.read
    rw [←w.process_pair d,Junction.Law.pair] at h
    exact ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable h
  have second := w.read (d.decoder b) (fun _ => rfl)
  filter_upwards [w.true_output d |>.quasiMeasurePreserving.ae first,
    w.state_law.quasiMeasurePreserving.ae second,w.input_edges] with z hz read ok
  exact hz.trans (congrArg c.idx (read (t.output n d.label z)
    (d.increments ok (paint (t.peaks n z.1) z.2))).1)

theorem shift_state (m : ℕ) : ∀ᵐ z ∂w.input,
    (w.process d).state (shift m (t.output n d.label z)) = c.idx (z.1 m) := by
  have step : MeasurePreserving (Prod.map (shift m) (moveField m)) w.input w.input :=
    (moves w.chain.stationary m).prod (moveField_law _)
  filter_upwards [step.quasiMeasurePreserving.ae c.state] with z hz
  simp only [Prod.map_fst,shift,zero_add] at hz
  rw [←output_move]
  exact hz

end Names
end Weights

end CutOverlaps.History.Tail
end

/-! Decode a common line in an arbitrary quotient. Revealed positions may be repeated in both digit lists, or set to zero on both sides. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Peel
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem modular {B n : ℕ} (h : 0 < B) {V : Submodule ℝ E} {w : E} (hw : w ∉ V)
    (u v : Fin n → Fin (B+1)) {x y : Fin n → E}
    (along : ∀ i, x i - y i = ((u i).val:ℝ) • w - ((v i).val:ℝ) • w)
    (e : (∑ i : Fin n, ((B:ℝ)/(B+1))^i.val • x i) -
      (∑ i : Fin n, ((B:ℝ)/(B+1))^i.val • y i) ∈ V) :
    u = v := by
  rw [←Finset.sum_sub_distrib] at e
  simp only [←smul_sub,along] at e
  simp only [smul_sub,smul_smul] at e
  rw [Finset.sum_sub_distrib,←Finset.sum_smul,←Finset.sum_smul,←sub_smul] at e
  apply unique h
  exact sub_eq_zero.mp (by_contra fun bad => hw ((Submodule.smul_mem_iff _ bad).mp e))

end Peel

end CutOverlaps.History.Tail
end

/-! Entropy of finite reports tends to zero as a single atom tends to full mass. The distinguished label and even the measured source may vary. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction
namespace Peel
variable {I : Type*} [Fintype I] [Nonempty I]

theorem entropy_formula (μ : Measure X) [IsProbabilityMeasure μ] (R : Report X I) :
    Report.H μ R * Real.log 2 = ∑ i, Real.negMulLog (Report.mass μ R i) := by
  have h := (R.sum (g := fun i => bits (Report.mass μ R i)) (Report.uniform μ R).1).tsum_eq
  rw [tsum_fintype] at h
  change _ = Report.H μ R at h
  rw [←h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bits,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne',Real.negMulLog]
  ring

theorem calm (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (R : ℕ → Report X I) (k : ℕ → I)
    (h : Tendsto (fun n => Report.mass (μ n) (R n) (k n)) atTop (𝓝 1)) :
    Tendsto (fun n => Report.H (μ n) (R n) * Real.log 2) atTop (𝓝 0) := by
  let i₀ : I := Classical.arbitrary _
  let j := fun n => Equiv.swap i₀ (k n)
  let a := fun i n => Report.mass (μ n) (R n) (j n i)
  have t (i : I) : Tendsto (a i) atTop (𝓝 (if i = i₀ then 1 else 0)) := by
    split_ifs with e
    · subst i
      simpa only [a,j,Equiv.swap_apply_left] using h
    have u := (tendsto_const_nhds (x := (1:ℝ))).sub h
    rw [sub_self] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun n => Report.nn _ _ _) ?_
    intro n
    have ne : j n i ≠ k n := by
      intro q
      apply e
      exact (j n).injective (q.trans (Equiv.swap_apply_left _ _).symm)
    have v := (Report.total (μ n) (R n)).summable.sum_le_tsum
      {j n i,k n} (fun i _ => Report.nn _ _ _)
    rw [Finset.sum_pair ne,(Report.total _ _).tsum_eq] at v
    exact le_sub_iff_add_le.mpr v
  have c (i : I) : Tendsto (fun n => Real.negMulLog (a i n)) atTop (𝓝 0) := by
    have r := Real.continuous_negMulLog.continuousAt.tendsto.comp (t i)
    split_ifs at r <;> simpa only [Real.negMulLog_zero,Real.negMulLog_one] using r
  have u := tendsto_finset_sum Finset.univ (fun i _ => c i)
  simp only [Finset.sum_const_zero] at u
  refine u.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [entropy_formula]
  exact Equiv.sum_comp (j n) (fun i => Real.negMulLog (Report.mass (μ n) (R n) i))

end Peel

end CutOverlaps.History.Tail
end

/-! Every active state is a relabelled vertex with its prescribed stationary mass. A positive edge uniquely determines the group increment, and every observed symbol is possible from every active state. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

namespace Names
variable {w d} (c : w.Names d)

theorem mass : (w.process d).μ ((w.process d).cell (c.idx i)) = ENNReal.ofReal (w.π i) := by
  rw [←(w.true_output d).measure_preimage ((w.process d).cell_m _).nullMeasurableSet]
  have a : MeasurableSet {x : Path ℕ | x 0 = i} := measurable_pi_apply _ (measurableSet_singleton _)
  refine Eq.trans (measure_congr ?_) ((w.state_law.measure_preimage a.nullMeasurableSet).trans
    (w.chain.visit i 0))
  filter_upwards [c.state] with z hz
  change ((w.process d).state (t.output n d.label z) = c.idx i) = (z.1 0 = i)
  rw [hz,c.injective.eq_iff]

theorem live : c.idx i ∈ (w.process d).active := by
  change (w.process d).μ _ ≠ 0
  rw [c.mass]
  exact (ENNReal.ofReal_pos.mpr (w.chain.pos i)).ne'

theorem find {s : ℕ} (h : s ∈ (w.process d).active) : ∃ j, c.idx j = s := by
  change (w.process d).μ ((w.process d).cell s) ≠ 0 at h
  rw [←(w.true_output d).measure_preimage ((w.process d).cell_m _).nullMeasurableSet] at h
  obtain ⟨z,hz,ok⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae c.state)
  exact ⟨z.1 0,ok.symm.trans hz⟩

theorem label {i j : ℕ} {a : SymbolPair A b} (e : (w.process d).edge (c.idx i) a (c.idx j)) :
    d.step a.1 = d.state i * (d.state j)⁻¹ := by
  let K := (w.process d).cell (c.idx i) ∩ {x | x 0 = a} ∩ (shift 1 ⁻¹' (w.process d).cell (c.idx j))
  have m : MeasurableSet K := (((w.process d).cell_m _).inter
    (measurable_pi_apply _ (measurableSet_singleton _))).inter
      ((measurable_shift _) ((w.process d).cell_m _))
  have pos : (w.process d).μ K ≠ 0 := by
    intro z
    have h : ∀ᵐ x ∂(w.process d).μ, x ∉ K := ae_iff.mpr (by simpa only [not_not] using z)
    obtain ⟨x,hx,hy,hh,hf⟩ := (w.process d).forward e h
    rw [List.length_singleton,chunk_one,List.cons.injEq] at hh
    exact hf ⟨⟨hx,hh.1⟩,hy⟩
  rw [←(w.true_output d).measure_preimage m.nullMeasurableSet] at pos
  obtain ⟨z,⟨⟨hz,r⟩,hz'⟩,u,v,l⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae (c.state.and ((c.shift_state 1).and w.input_edges)))
  have li := c.injective (u.symm.trans hz)
  have lj := c.injective (v.symm.trans hz')
  rw [←li,←lj,←show t.output n d.label z 0 = a from r]
  exact d.legal _ _ (l 0)

theorem leave (a : SymbolPair A b) :
    ∃ j, (w.process d).edge (c.idx i) a (c.idx j) := by
  have ac : (w.piece d i).joint ≪ (w.mixture d).p :=
    dominated (p := w.π) (i := i) (fun j => (w.piece d j).joint) (w.chain.pos i)
  have h := (w.process d).edge_ae
  have eq : (w.process d).μ = (w.mixture d).p.map sew := w.realize d
  rw [eq] at h
  have r := ac.ae_le (ae_of_ae_map sew_m.aemeasurable h)
  have pos := w.full_piece d i (fun _ => a) 1
  rw [Measure.snd,Measure.map_apply measurable_snd (front_m _ _)] at pos
  obtain ⟨z,hz,hs,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae ((c.piece i).and r))
  have h0 : (w.process d).state (sew z) = c.idx i := by
    unfold Junction.Law.state Junction.past
    rw [cut_sew]
    exact hs
  have h1 : sew z 0 = a := hz 0 (by decide)
  rw [h0,h1] at he
  obtain ⟨j,hj⟩ := c.find ((w.process d).route_right he)
  exact ⟨j,hj.symm ▸ he⟩

end Names
end Weights

end CutOverlaps.History.Tail
end

/-! On a fixed state trajectory, any two digit strings agreeing off the root have identical translation only if they agree everywhere. The line that survives transport is the initial rotation of the unit axis. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [NeZero b] (s : Frame A E) (x : Path ℕ)
  (z : Tracks b) (m : ℕ)

def word := mark s.toGenerators.encoding.label x z
def turn (i : ℕ) := s.toGenerators.state (x i)
def contribution (i : Fin m) :=
  (turn s x 0 * (turn s x i.val)⁻¹) ((system s b).b (word s x z i.val))

def packed (i : Fin m) : Fin (b*b+1) :=
  ⟨digit (z.1 i.val,z.2 i.val),digit_lt _⟩

theorem translation (h : ∀ k, s.toGenerators.tree.edge (x k) (x (k+1))) :
    points (system s b).f (chunk m (word s x z)) 0 =
      ∑ i : Fin m, ((↑(b*b:ℕ):ℝ)/(↑(b*b:ℕ)+1))^i.val • contribution s x z m i := by
  have e (i : ℕ) (_hi : i < m) :
      (system s b).U (word s x z i) = turn s x i * (turn s x (i+1))⁻¹ := by
    rw [turn,turn,Nat.cast_succ]
    exact s.toGenerators.encoding.legal _ _ (h i)
  rw [Peel.expand _ (r := ratio b) (fun _ => rfl) _ (turn s x) e,map_zero,smul_zero,add_zero]
  simp only [ratio,base,Nat.cast_add,Nat.cast_one,contribution]

theorem at_root (i : Fin m) (h : x i.val = 0) :
    contribution s x z m i =
      ((packed z m i).val:ℝ) • ((base b:ℝ)⁻¹ • turn s x 0 s.axis) := by
  rw [contribution,show turn s x i.val = 1 by rw [turn,h,s.toGenerators.root],
    inv_one,mul_one,smul_smul,←div_eq_mul_inv]
  exact map_smul (turn s x 0) _ _

theorem recover (y : Tracks b) (h : ∀ k, s.toGenerators.tree.edge (x k) (x (k+1)))
    (same : ∀ i : Fin m, x i.val ≠ 0 → (z.1 i.val,z.2 i.val) = (y.1 i.val,y.2 i.val))
    (e : points (system s b).f (chunk m (word s x z)) 0 =
      points (system s b).f (chunk m (word s x y)) 0) :
    ∀ i : Fin m, (z.1 i.val,z.2 i.val) = (y.1 i.val,y.2 i.val) := by
  have nonzero : (base b:ℝ)⁻¹ • turn s x 0 s.axis ∉ (⊥ : Submodule ℝ E) := by
    rw [Submodule.mem_bot,smul_eq_zero,not_or]
    refine ⟨inv_ne_zero (by exact_mod_cast (base_pos b).ne'),?_⟩
    intro a
    have l := (turn s x 0).norm_map s.axis
    rw [a,norm_zero,s.unit] at l
    exact zero_ne_one l
  have eq := Peel.modular (Nat.mul_pos (NeZero.pos b) (NeZero.pos b)) nonzero
    (packed z m) (packed y m) (x := contribution s x z m) (y := contribution s x y m)
  have hd : packed z m = packed y m := by
    refine eq (fun i => ?_) ?_
    · by_cases h0 : x i.val = 0
      · rw [at_root _ _ _ _ _ h0,at_root _ _ _ _ _ h0]
      have r := same i h0
      simp only [contribution,system,word,mark,packed,r,sub_self]
    rw [translation _ _ _ _ h,translation _ _ _ _ h] at e
    rw [Submodule.mem_bot]
    exact sub_eq_zero.mpr e
  exact fun i => digit_injective (congrArg Fin.val (congrFun hd i))

end Example

end CutOverlaps.History.Tail
end

/-! In every conditional carrier, two self-loops with different translations supply the axis. Intersecting all directions yields a common invariant space for all rotations, hence the full Euclidean space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

variable (c : w.Names s.toGenerators.encoding)

abbrev source := w.process s.toGenerators.encoding
abbrev maps (s : Frame A E) (b : ℕ) [NeZero b] := (system s b).system

theorem image {i j : ℕ} {a : SymbolPair A b}
    (h : (source w).edge (c.idx i) a (c.idx j)) {z : E}
    (hz : z ∈ (source w).room (maps s b).Y (c.idx j)) :
    (system s b).f a z ∈ (source w).room (maps s b).Y (c.idx i) := by
  rw [←(maps s b).atlas (source w) _ _ _ h]
  exact AffineSubspace.mem_map.mpr ⟨z,hz,rfl⟩

theorem room_nonempty (i : ℕ) :
    ((source w).room (maps s b).Y (c.idx i) : Set E).Nonempty :=
  ((source w).room_carries (maps s b).measurable _).live (c.live i)

theorem axis (i : ℕ) : s.axis ∈ ((source w).room (maps s b).Y (c.idx i)).direction := by
  obtain ⟨a,ha⟩ := s.idle
  obtain ⟨z,hz⟩ := room_nonempty w c i
  have hit (k : Fin b × Fin b) : ((digit k:ℝ) / base b) • s.axis +
      ratio b • s.step a z ∈ (source w).room (maps s b).Y (c.idx i) := by
    obtain ⟨j,he⟩ := c.leave i (a,k)
    have e := c.label he
    change s.step a = s.toGenerators.state i * (s.toGenerators.state j)⁻¹ at e
    rw [ha] at e
    have ij := s.toGenerators.unique (mul_inv_eq_one.mp e.symm)
    subst j
    exact image w c he hz
  let l : Fin b × Fin b := (0,0)
  let r : Fin b × Fin b := (0,⟨1,w.base⟩)
  have ne : l ≠ r := fun h => Nat.zero_ne_one (congrArg (fun q : Fin b × Fin b => q.2.val) h)
  have u : ((digit l:ℝ) / base b - (digit r:ℝ) / base b) ≠ 0 :=
    sub_ne_zero.mpr (mt (div_left_inj' (show (base b:ℝ) ≠ 0 by exact_mod_cast (base_pos b).ne')).mp
      (by exact_mod_cast (digit_injective.ne ne)))
  have h := AffineSubspace.vsub_mem_direction (hit l) (hit r)
  rw [vsub_eq_sub,add_sub_add_right_eq_sub,←sub_smul] at h
  exact (Submodule.smul_mem_iff _ u).mp h

theorem room (i : ℕ) : (source w).room (maps s b).Y (c.idx i) = ⊤ := by
  let F := fun i => ((source w).room (maps s b).Y (c.idx i)).direction
  let U := ⨅ i, F i
  have h : s.axis ∈ U := (Submodule.mem_iInf F).mpr (axis w c)
  have acts (a : A) (x : E) (hx : x ∈ U) : s.step a x ∈ U := by
    refine (Submodule.mem_iInf F).mpr fun k => ?_
    obtain ⟨j,he⟩ := c.leave k (a,0,0)
    have e := ((maps s b).atlas (source w)).tangent _ _ _ he
    change direction ((system s b).f (a,0,0)) (F j) = F k at e
    rw [←e,SimInput.rotation]
    exact Submodule.mem_map.mpr ⟨x,(Submodule.mem_iInf F).mp hx j,rfl⟩
  rcases s.trivial U acts with zero|all
  · rw [zero,Submodule.mem_bot] at h
    exact (one_ne_zero (s.unit.symm.trans (h ▸ norm_zero))).elim
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty (room_nonempty w c i)).mp
  exact top_unique (all ▸ (iInf_le F i : U ≤ F i))

theorem full_room {k : ℕ} (hk : k ∈ (source w).active) :
    (source w).room (maps s b).Y k = ⊤ := by
  let r := w.names s.toGenerators.encoding
  obtain ⟨i,rfl⟩ := r.find hk
  exact room w r i

theorem carrier : (maps s b).carrier (source w) = ⊤ := by
  let r := w.names s.toGenerators.encoding
  have h : ∀ᵐ y ∂(source w).μ, (maps s b).Y y ∈ (maps s b).carrier (source w) :=
    (ae_of_ae_map (maps s b).measurable.aemeasurable Measure.support_mem_ae).mono
      fun _ hy => subset_affineSpan ℝ _ hy
  refine top_unique ?_
  rw [←room w r 0]
  exact (source w).room_le (maps s b).measurable (h.mono fun _ hy _ => hy)

end Example

end CutOverlaps.History.Tail
end

/-! Select root positions avoiding every possible left and right leg, using only the hidden chain. The union bound counts each nonroot state at most twice its radius. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Ink
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ}

namespace Tree
variable (t : Tree) (n : ℕ) (k : ℤ)

def cover (r : ℕ → ℤ) : Set (Path ℕ) :=
  ⋃ j : ℕ, ⋃ i : Fin (t.radius n j), {x | x (r i.val) = j+1}

def safe : Set (Path ℕ) := {x | x k = 0} \
  (t.cover n (fun i => k+i+1) ∪ t.cover n (fun i => k-i))

theorem cover_m (r : ℕ → ℤ) : MeasurableSet (t.cover n r) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurable_pi_apply _ (measurableSet_singleton _)

theorem safe_m : MeasurableSet (t.safe n k) :=
  (measurable_pi_apply _ (measurableSet_singleton _)).diff
    ((t.cover_m _ _).union (t.cover_m _ _))

variable {t n} {x : Path ℕ} {p : Spot}

theorem blockedA (hp : p ∈ t.peaks n x) (i : Fin (t.radius n p.2)) :
    x ∉ t.safe n (sitesA (t.radius n) p i) := by
  intro h
  apply h.2
  left
  refine mem_iUnion.mpr ⟨p.2,mem_iUnion.mpr ⟨i,?_⟩⟩
  change x (sitesA (t.radius n) p i + i.val + 1) = _
  rw [sitesA,leftSite,show p.1 - i.val - 1 + i.val + 1 = p.1 by omega]
  exact hp.1

theorem blockedB (hp : p ∈ t.peaks n x) (i : Fin (t.radius n p.2)) :
    x ∉ t.safe n (sitesB (t.radius n) p i) := by
  intro h
  apply h.2
  right
  refine mem_iUnion.mpr ⟨p.2,mem_iUnion.mpr ⟨i,?_⟩⟩
  change x (sitesB (t.radius n) p i - i.val) = _
  rw [sitesB,rightSite,add_sub_cancel_right]
  exact hp.1

end Tree

namespace Weights
variable (w : Weights t n b Φ)

def duration := ∑' j : ℕ, (t.radius n j:ℝ) * w.π (j+1)
def density := w.π 0 - 2 * w.duration

theorem cover (r : ℕ → ℤ) : w.chain.law.real (t.cover n r) ≤ w.duration := by
  let f := fun j : ℕ => (t.radius n j:ℝ) * w.π (j+1)
  have h : Summable f := w.choice.duration.1
  have nn (j) : 0 ≤ f j := mul_nonneg (Nat.cast_nonneg _) (w.pos _).le
  have m : w.chain.law (t.cover n r) ≤ ENNReal.ofReal (∑' j, f j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg nn h]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun j => ?_))
    refine (measure_iUnion_le _).trans ?_
    simp only [f,w.chain.visit,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact le_rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top m).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg nn))

theorem fraction (k : ℤ) : w.density ≤ w.chain.law.real (t.safe n k) := by
  apply le_trans _ le_measureReal_diff
  have a := (measureReal_union_le (μ := w.chain.law) _ _).trans
    (add_le_add (w.cover (fun i => k+i+1)) (w.cover (fun i => k-i)))
  have u : w.chain.law.real {x | x k = 0} = w.π 0 := by
    rw [measureReal_def,w.chain.visit,ENNReal.toReal_ofReal (w.chain.pos _).le]
    rfl
  rw [density,two_mul,u]
  exact sub_le_sub_left a _

end Weights

end CutOverlaps.History.Tail
end

/-! A moving rank-one family is carried exactly by the decoded edges, whereas ordinary invariant subspaces can only be zero and the whole space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

open Submodule Similarities

abbrev names := w.names s.toGenerators.encoding
abbrev root := (names w).idx 0

def planesAt (k : ℕ) : Submodule ℝ E :=
  if k ∈ (source w).active
    then ℝ ∙ (s.toGenerators.state (Function.invFun (names w).idx k) s.axis)
    else ⊥

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem plane_at (i : ℕ) : planesAt w ((names w).idx i) = ℝ ∙ (s.toGenerators.state i s.axis) := by
  rw [planesAt,if_pos ((names w).live i),Function.leftInverse_invFun (names w).injective]

def line : Family (source w) (maps s b).Y (maps s b).f := by
  refine ⟨planesAt w,⟨?_,?_,fun _ hk => if_neg hk⟩⟩
  · intro k hk
    rw [full_room w hk,AffineSubspace.direction_top]
    exact le_top
  intro u a v h
  obtain ⟨i,rfl⟩ := (names w).find ((source w).route_left h)
  obtain ⟨j,rfl⟩ := (names w).find ((source w).route_right h)
  change direction ((system s b).f a) _ = _
  rw [plane_at,plane_at,SimInput.rotation,Submodule.map_span,Set.image_singleton]
  have e : s.step a.1 = s.toGenerators.state i * (s.toGenerators.state j)⁻¹ := (names w).label h
  change ℝ ∙ s.step a.1 (s.toGenerators.state j s.axis) = _
  rw [←apply_mul,e,inv_mul_cancel_right]

theorem root_line : (line w).val (root w) = ℝ ∙ s.axis := by
  change planesAt w ((names w).idx 0) = _
  rw [plane_at,s.toGenerators.root]
  rfl

theorem squareCost {k : ℕ} (hk : k ∈ (source w).active) : dimension ((line w).val k) = 1 := by
  obtain ⟨i,rfl⟩ := (names w).find hk
  have h : s.toGenerators.state i s.axis ≠ 0 := by
    intro bad
    have l := (s.toGenerators.state i).norm_map s.axis
    rw [bad,norm_zero,s.unit] at l
    exact zero_ne_one l
  change dimension (planesAt w _) = 1
  rw [dimension,plane_at,finrank_span_singleton h,Nat.cast_one]

theorem rigid {V : Submodule ℝ E} (h : (maps s b).stable (source w) V) :
    V = ⊥ ∨ V = ⊤ := by
  apply s.trivial
  intro a x hx
  have e := ((system s b).invariant V).mp h.2 (a,0,0)
  exact e.le (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

end Example

end CutOverlaps.History.Tail
end
