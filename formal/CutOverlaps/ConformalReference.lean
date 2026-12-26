import CutOverlaps.ConformalDuality
import CutOverlaps.PointDrift
import DistinctPressure.PressureSeries

/-! Signed finite observations under the spelling trial. An upper
bound follows by applying the one-sided drift estimate to -F. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

variable (q : Law A) (F : A → ℝ) {a : ℝ}

omit [MeasurableSingletonClass A] in
theorem eval_iid : MeasurePreserving (fun x : Path A => x 0) (iid q).μ (realize q) :=
  ⟨measurable_pi_apply 0,Measure.infinitePi_map_eval (fun _ : ℤ => realize q) 0⟩

theorem eval_iid_mean : ∫ x, F (x 0) ∂(iid q).μ = mean q F := by
  rw [←integral_map (eval_iid q).measurable.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable,(eval_iid q).map_eq,
    ←atoms_mean,realize_eq]

theorem iid_lower (lt : a < mean q F) :
    ∀ᵐ x ∂(iid q).μ, ∀ᶠ j in atTop, j*a ≤ ∑ i, F (block 0 j x i) := by
  obtain ⟨C,b⟩ := (finite_range F).bddAbove
  have e : Ergodic (shift 1) (iid q).μ := (Line.bernoulli (realize q)).ergodic one_ne_zero
  have bound (x : Path A) : F (x 0) ≤ C := b (mem_range_self _)
  have it := (eval_iid q).integrable_comp_of_integrable (Integrable.of_finite (f := F))
  have p := Drift.point_lower e ((measurable_of_finite F).comp (measurable_pi_apply 0)) it
    bound (lt.trans_eq (eval_iid_mean q F).symm)
  filter_upwards [p] with x hx
  filter_upwards [hx] with j hj
  rw [Drift.path_total,←Fin.sum_univ_eq_sum_range] at hj
  simpa only [Function.comp_apply,block,shift,Nat.cast_zero,zero_add,add_zero] using hj

theorem iid_upper (lt : mean q F < a) :
    ∀ᵐ x ∂(iid q).μ, ∀ᶠ j in atTop, ∑ i, F (block 0 j x i) ≤ j*a := by
  have h : -a < mean q (fun i => -F i) := by
    simpa only [mean,mul_neg,Finset.sum_neg_distrib] using neg_lt_neg lt
  filter_upwards [iid_lower q _ h] with x hx
  filter_upwards [hx] with j hj
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] using hj

end CutOverlaps.Lorentz.Spectrum
end

/-! Recovering the real limsup condition from uniform block bounds,
in particular for positive quasi-Bernoulli reference measures. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

open scoped ENNReal
variable [Nonempty A]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem delta_iff {F : Charge A} :
    Tendsto (delta F) atTop (𝓝 0) ↔ Condition F := by
  refine ⟨of_delta,fun cond => ENNReal.tendsto_nhds_zero.mpr ?_⟩
  intro ε he
  by_cases inf : ε = ⊤
  · exact Eventually.of_forall fun _ => inf.symm ▸ le_top
  have pos := ENNReal.toReal_pos he.ne' inf
  filter_upwards [cond _ pos,eventually_gt_atTop 0] with m hm pm
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hm,eventually_gt_atTop 0] with j hj pj
  refine iSup_le fun w => (ENNReal.ofReal_le_iff_le_toReal inf).mpr ?_
  have h := hj (MobiusOverlaps.Cuts.extend w)
  rw [discrepancy,←Fin.sum_univ_eq_sum_range] at h
  simp only [←chunk_block,read_extend] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos pj pm))).mpr h

variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ]

theorem ls_of_quasi (pos : ∀ n w, 0 < prefixLaw ρ n w)
    {B : ℝ} (hb : 1 ≤ B)
    (bounds : ∀ m n, ∀ (w : Word A m) (v : Word A n),
      prefixLaw ρ m w * prefixLaw ρ n v ≤ B * prefixLaw ρ (m+n) (Fin.append w v) ∧
      prefixLaw ρ (m+n) (Fin.append w v) ≤ B * (prefixLaw ρ m w * prefixLaw ρ n v)) :
    LS ρ := by
  have p := one_pos.trans_le hb
  have nn : 0 ≤ -bits B := by
    rw [bits,neg_div,neg_neg]
    exact div_nonneg (Real.log_nonneg hb) log_two_pos.le
  refine ⟨pos,delta_iff.mpr ((condition_iff _).mpr (Almost.regular ?_ nn))⟩
  intro m n x
  have e : Fin.append (block 0 m x) (block m n x) = block 0 (m+n) x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [block]
    intro j
    simp [block]
  have z := bounds m n (block 0 m x) (block m n x)
  rw [e] at z
  have a := bits_le (mul_pos (pos _ _) (pos _ _)) z.1
  have b := bits_le (pos _ _) z.2
  rw [bits_mul (pos _ _) (pos _ _),bits_mul p (pos _ _)] at a
  rw [bits_mul p (mul_pos (pos _ _) (pos _ _)),bits_mul (pos _ _) (pos _ _)] at b
  unfold surprise
  exact abs_le.mpr (by constructor <;> linarith only [a,b])

end CutOverlaps.Lorentz.Spectrum
end

/-! A positive independent spelling law has zero block error at
every packet length, including for a nonuniform alphabet. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def future (x : Path A) (i : ℕ) := x i

omit [Fintype A] [MeasurableSingletonClass A] in
theorem future_meas : Measurable (future (A := A)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable (p : Law A)

def independent := (iid p).μ.map future

instance independent_prob : IsProbabilityMeasure (independent p) :=
  Measure.isProbabilityMeasure_map future_meas.aemeasurable

theorem independent_weight (w : Word A n) :
    prefixLaw (independent p) n w = ∏ i, p (w i) := by
  rw [prefix_eq,←iid_weight p w,window_eq,independent]
  rw [map_measureReal_apply future_meas
    (show MeasurableSet {x | firstWord n x = w} from (first_measurable n) (measurableSet_singleton w))]
  have e : future ⁻¹' {x | firstWord n x = w} = cylinder 0 w := by
    ext x
    change firstWord n (future x) = w ↔ block 0 n x = w
    have u : firstWord n (future x) = block 0 n x := by
      funext j
      simp [firstWord,future,block]
    rw [u]
  rw [e]

variable [Nonempty A] (hp : ∀ i, 0 < p i)
include hp

theorem independent_zero (m : ℕ) :
    delta (surprise (independent p)) m = 0 := by
  have eq (n : ℕ) (x : Path A) (t : ℕ) : surprise (independent p) n (block t n x) =
      ∑ i ∈ Finset.range n, bits (p (x ((t:ℤ)+i))) := by
    rw [surprise,independent_weight,bits,Real.log_prod (fun i _ => (hp _).ne'),
      ←Finset.sum_neg_distrib,Finset.sum_div,←Fin.sum_univ_eq_sum_range]
    rfl
  have close : Almost (surprise (independent p)) 0 := by
    intro a b x
    rw [eq,eq,eq,Finset.sum_range_add]
    simp
  apply le_antisymm _ (bot_le)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_gt_atTop 0] with j hj
  refine iSup_le fun w => ?_
  have h := close.sum le_rfl m j hj (MobiusOverlaps.Cuts.extend w)
  rw [discrepancy,←Fin.sum_univ_eq_sum_range,mul_zero] at h
  simp only [←chunk_block,read_extend] at h
  rw [le_antisymm h (abs_nonneg _),zero_div,ENNReal.ofReal_zero]
  exact le_rfl

theorem independent_ls : LS (independent p) := by
  refine ⟨fun n w => ?_,?_⟩
  · rw [independent_weight]
    exact Finset.prod_pos fun i _ => hp _
  exact tendsto_const_nhds.congr fun n => (independent_zero p hp n).symm

end CutOverlaps.Lorentz.Spectrum
end

/-! The weighted pressure series converges strictly above its root. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A)

variable [Nonempty A] {u s : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem sum_pos (u s : ℝ) (n : ℕ) : 0 < M.sum u s n := by
  haveI : Nonempty (M.d.Out n) := ⟨M.d.read n (Classical.arbitrary _)⟩
  exact Finset.sum_pos (fun i _ => mul_pos (Real.rpow_pos_of_pos (M.reports_pos n i) _)
    (Real.rpow_pos_of_pos (M.pos n i) _)) Finset.univ_nonempty

theorem summable (hu : 0 ≤ u) (hs : M.S u < s) : Summable (M.sum u s) := by
  have neg := (M.weighted_strict hu hs).trans_eq (M.weighted_zero hu)
  have lt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
    (show M.pressure u s / 2 < 0 by linarith)
  apply (summable_geometric_of_lt_one (by positivity) lt).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have e := (M.weighted hu s).2.eventually_lt_const
    (show M.pressure u s < M.pressure u s / 2 by linarith)
  filter_upwards [e,eventually_gt_atTop 0] with n h hn
  rw [Real.norm_of_nonneg (M.sum_pos _ _ _).le]
  have pos : 0 < ((2:ℝ)^(M.pressure u s / 2))^n := by positivity
  apply (DistinctPressure.Pressure.bits_le_iff (M.sum_pos u s n) pos).mp
  rw [DistinctPressure.Pressure.bits_pow,DistinctPressure.Pressure.bits_two_rpow,mul_comm]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp h).le

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Uniform spelling costs on a concatenated packet, before taking
any expectations. The same bound applies to geometric and mass costs. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Nonempty A]
variable {m n : ℕ}

variable {F : Charge A} {ε : ℝ}

theorem close.stacked (a : close F n m ε) (he : 0 < ε) (hm : 0 < m)
    (V : Word A n → Word A m) (pad : ∀ w, Padded w (V w)) :
    ∀ᶠ j : ℕ in atTop, ∀ w : Word (Word A n) j,
      |F (j*m) (stack hm V w) - ∑ i, F n (w i)| ≤ j*(n*(3*ε/4)) := by
  filter_upwards [a.1,eventually_gt_atTop 0] with j b hj
  intro w
  let y := stack hm V w
  have h := b (MobiusOverlaps.Cuts.extend y)
  rw [difference,abs_div,abs_of_nonneg (Nat.cast_nonneg (j*m) : (0:ℝ) ≤ ↑(j*m:ℕ)),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hj hm)),discrepancy,
    ←Fin.sum_univ_eq_sum_range] at h
  have e (i : Fin j) : block (i.val*m) m (MobiusOverlaps.Cuts.extend y) = V (w i) := by
    rw [←chunk_block,read_extend]
    exact stack_chunk hm V w i
  simp only [read_extend,e,Nat.cast_mul] at h
  have c : |(∑ i, F m (V (w i))) - ∑ i, F n (w i)| ≤ j*(n*(ε/4)) := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (fun i _ => a.2.2 _ _ (pad (w i)))).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  have t : (m:ℝ) ≤ 2*n := by exact_mod_cast a.2.1
  refine (abs_sub_le _ _ _).trans ((add_le_add h c).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (Nat.cast_nonneg j) he.le)]

end CutOverlaps.Lorentz.Spectrum
end

/-! Typical trial words have simultaneous bounds for the two charges.
The likelihood ratio uses spellings, including on nontrivial fibres. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A)

namespace Packet
variable {M : Model A} (P : M.Packet n m) (q : Law (Word A n))
variable {a b ε : ℝ}

def admissible (a b : ℝ) (j : ℕ) (w : Word (Word A n) j) :=
  j*a ≤ M.geometric (j*m) (stack P.positive P.V w) ∧
  M.bill (j*m) (stack P.positive P.V w) ≤ bits (window (iid q) j w) + j*b

variable [Nonempty A] (hq : ∀ i, 0 < q i)

include hq in
theorem typical (hn : 0 < n) (he : 0 < ε) (ready : M.ready n m ε) :
    ∀ᵐ x ∂(iid q).μ, ∀ᶠ j in atTop,
      P.admissible q (n*(M.clock q-ε)) (n*(M.divergence q+ε)) j (block 0 j x) := by
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pe : 0 < n*(ε/4) := by positivity
  let F := fun w => M.bill n w - bits (q w)
  have G : n*M.clock q = mean q (M.geometric n) := by
    rw [time_eq,mul_div_cancel₀ _ pn.ne']
  have J : n*M.divergence q = mean q F := by
    rw [divergence,mul_div_cancel₀ _ pn.ne',KL]
    exact (mean_sub q _ _).symm
  have cheap := iid_upper q F (a := n*M.divergence q+n*(ε/4)) (by rw [J]; linarith only [pe])
  have fast := iid_lower q (M.geometric n) (a := n*M.clock q-n*(ε/4))
    (by rw [G]; linarith only [pe])
  filter_upwards [cheap,fast] with x hx hy
  filter_upwards [hx,hy,ready.1.stacked he P.positive P.V P.padded,
    ready.2.stacked he P.positive P.V P.padded] with j billBound speedBound geom total
  let w := block 0 j x
  have info : bits (window (iid q) j w) = ∑ i, bits (q (w i)) := by
    rw [iid_weight,bits,Real.log_prod (fun i _ => (hq _).ne'),←Finset.sum_neg_distrib,
      Finset.sum_div]
    rfl
  change (∑ i, (M.bill n (w i) - bits (q (w i)))) ≤ _ at billBound
  change _ ≤ ∑ i, M.geometric n (w i) at speedBound
  rw [Finset.sum_sub_distrib,←info] at billBound
  unfold admissible
  constructor
  · linarith only [speedBound,(abs_le.mp (geom w)).1]
  · linarith only [billBound,(abs_le.mp (total w)).2]

end Packet
end Model
end CutOverlaps.Lorentz.Spectrum
end
