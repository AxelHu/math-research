import CutOverlaps.JunctionWagers

/-! The common event has probability tending to one by the ordinary
ergodic theorem, with no rate required. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

namespace BlockPrice
open Clock

variable {K : Set (Submodule ℝ E)} {α : ℝ} {z : Stream A}
    (b : S.BlockPrice p K α (listFee E C R)) (L : List A → Submodule ℝ E)

variable {k : ℕ}

variable {q : ℝ}

theorem earnings (hq : 0 < q) :
    ∀ᵐ x ∂p.μ, ∀ᶠ t : ℝ in atTop, (turns q t:ℝ) * b.m * b.needed ≤
      score (turns q t*b.m) b.income x := by
  have i := (integrable_const (μ := p.μ) b.cap).mono_nonneg
    (b.meas.comp past_m).aestronglyMeasurable (ae_of_all _ fun x => (b.bound (past x)).1)
      (ae_of_all _ fun x => (b.bound (past x)).2)
  have h : b.needed < ∫ x, (b.g ∘ past) x ∂p.μ := by
    simpa only [Law.pasts,integral_map past_m.aemeasurable b.meas.aestronglyMeasurable]
      using b.mean
  filter_upwards [Average.lower p.erg (b.meas.comp past_m) i
    (fun x => (b.bound (past x)).1) h] with x hx
  have u := sessions hq b.long
  filter_upwards [u.eventually hx,u.eventually (eventually_gt_atTop 0)] with t ht e
  rw [Average.avg,le_div_iff₀ (Nat.cast_pos.mpr e),Drift.path_total,Nat.cast_mul,mul_comm] at ht
  exact ht

theorem unspent (d : IntegrableWords p S) (hq : 0 < q)
    (e : q * S.precision p b.m < 1) :
    ∀ᵐ x ∂p.μ, ∀ᶠ t : ℝ in atTop, x ∈ S.early t (turns q t*b.m+b.m) := by
  filter_upwards [Average.point p.erg S.loss_m d.clock (fun x => (S.loss_pos x).le)] with x hx
  have l : Tendsto (fun t => turns q t*b.m+b.m) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) (sessions hq b.long)
  have k := (hx.comp l).mul (full_time hq b.m)
  have h : (∫ y, S.loss y ∂p.μ) * (q * b.m) < 1 := by
    change Trip.chi p S.ρ * (q * b.m) < 1
    unfold precision at e
    linarith only [e]
  filter_upwards [k.eventually_lt_const h,l.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℝ)] with t ht hn pt
  let n := turns q t*b.m+b.m
  change Drift.total (shift 1) S.loss n x / n * ((n:ℝ)/t) < 1 at ht
  rw [←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',div_lt_iff₀ pt,
    one_mul,←IntegrableWords.word_loss] at ht
  exact (Real.exp_lt_exp.mpr (neg_lt.mp ht)).trans_eq (Real.exp_log (Trip.factor_pos S.pos _))

theorem kept (d : IntegrableWords p S) (hq : 0 < q) (e : q * S.precision p b.m < 1) :
    Tendsto (fun t => p.μ.real (b.good t (turns q t))ᶜ) atTop (𝓝 0) := by
  apply eventually_full (fun _ => (b.good_before _ _).1)
  filter_upwards [b.unspent d hq e,b.earnings hq] with _ h k using h.and k

end BlockPrice

end Similarities

end CutOverlaps.History.Junction
end

/-! A common restriction and a further exponentially rare event for
each direction. All exceptional past sets are independent of direction.
The estimate is uniform over every center. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

variable {K : Set (Submodule ℝ E)} {κ α : ℝ}

def Deletion (S : Similarities A E) (p : Law A) (K : Set (Submodule ℝ E)) (κ C : ℝ) : Prop :=
  ∃ (c : ℝ) (G : ℝ → Set (Path A)) (B : ℝ → Submodule ℝ E → Set (Path A)),
    0 < c ∧ (∀ t, S.Before t (G t)) ∧ (∀ t, ∀ J ∈ K, S.Before t (B t J)) ∧
    Tendsto (fun t => p.μ.real (G t)ᶜ) atTop (𝓝 0) ∧
    ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂p.pasts, ∀ J ∈ K,
      (p.fresh z).real (B t J) ≤ Real.exp (-(c*t)) ∧ ∀ a : E,
        (p.fresh z).real ((G t \ B t J) ∩
          {x | dist (S.project J x) a ≤ C * Real.exp (-t)}) ≤ Real.exp (-(κ*t))

omit [BorelSpace E] in
theorem free (e : κ ≤ 0) : S.Deletion p K κ C := by
  refine ⟨1,fun _ => univ,fun _ _ => ∅,one_pos,fun _ => ⟨MeasurableSet.univ,
    fun _ _ _ _ _ => Iff.rfl⟩,fun _ _ _ => ⟨MeasurableSet.empty,
      fun _ _ _ _ _ => Iff.rfl⟩,by simp,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact ae_of_all _ fun _ _ _ => ⟨by simp [(Real.exp_pos _).le],
    fun _ => measureReal_le_one.trans (Real.one_le_exp_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg e ht)))⟩

namespace BlockPrice
open Clock
variable (b : S.BlockPrice p K α (listFee E C R))

theorem apply_to (d : IntegrableWords p S) (pr : 0 ≤ R) (h : ∀ x, ‖S.Y x‖ ≤ R)
    (pc : 0 ≤ C) (pκ : 0 < κ) (e : κ < α) {D : Set (Submodule ℝ E)}
    (allowed : ∀ J ∈ D, S.Allows K J (Real.exp (-b.cap))) : S.Deletion p D κ C := by
  obtain ⟨a,ka,la⟩ := exists_between e
  have pa := pκ.trans ka
  have pα := pκ.trans e
  have pp : 0 < S.precision p b.m := mul_pos (Nat.cast_pos.mpr b.long) d.positive_chi
  let q := a / (α * S.precision p b.m)
  have pq : 0 < q := div_pos pa (mul_pos pα pp)
  have eq : q * (α * S.precision p b.m) = a := div_mul_cancel₀ _ (mul_pos pα pp).ne'
  have rq : q * S.precision p b.m < 1 := by
    apply (mul_lt_mul_iff_right₀ pα).mp
    rw [mul_left_comm,eq,mul_one]
    exact la
  have rate := absorb pq b.long (show κ < q * (α * S.precision p b.m) by rwa [eq])
  obtain ⟨c,hc,lc⟩ := exists_between (mul_pos pq (slope_pos b.pos))
  have rare := absorb pq b.long lc
  choose L ok using (fun (J : D) u => allowed J.val J.property u)
  let f : Submodule ℝ E → List A → Submodule ℝ E :=
    fun J => if hj : J ∈ D then L ⟨J,hj⟩ else fun _ => ⊥
  have hf (J : Submodule ℝ E) (hj : J ∈ D) (u : List A) :
      f J u ∈ K ∧ S.Fits u J (f J u) (Real.exp (-b.cap)) := by
    rw [show f J = _ from dif_pos hj]
    exact ok _ u
  refine ⟨c,fun t => b.good t (turns q t),fun t J => b.bad (f J) t (turns q t),
    hc,fun t => b.good_before _ _,?_,b.kept d pq rq,?_⟩
  · obtain ⟨z,hz⟩ := b.ready.exists
    exact fun t J hj => (b.bad_bound (f J) hz (fun u => (hf J hj u).1) t _).1
  filter_upwards [rare,rate] with t rt kt
  filter_upwards [b.ready] with z hz
  intro J hj
  refine ⟨(b.bad_bound (f J) hz (fun u => (hf J hj u).1) t _).2.trans ?_,fun a =>
    (b.test (f J) h pr pc hz (fun u => (hf J hj u).2) t _ a).trans kt⟩
  rw [mul_comm (slope b.cap)]
  exact rt

end BlockPrice

end Similarities

end CutOverlaps.History.Junction
end

/-! Deletion for an invariant kernel and for a fixed neighborhood of it.
The latter holds before choosing any bound on a density. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

variable {κ ξ : ℝ} {K : Set (Submodule ℝ E)} {C : ℝ}

theorem block_deletion (k : K.Nonempty) (h : S.MeanFloor p K ξ)
    (pc : 0 ≤ C) (l : κ < ξ) :
    ∃ ε : ℝ, 0 < ε ∧ S.Deletion p {J | S.Allows K J ε} κ C := by
  by_cases hκ : κ ≤ 0
  · exact ⟨1,one_pos,free hκ⟩
  obtain ⟨R,r,b⟩ := d.bounded
  obtain ⟨a,ka,la⟩ := exists_between l
  obtain ⟨u⟩ := d.block_price la (listFee E C R) k h
  exact ⟨_,Real.exp_pos _,u.apply_to d r.le b pc (lt_of_not_ge hκ) ka fun _ hj => hj⟩

omit d [BorelSpace E] in
theorem restrict_deletion {K' : Set (Submodule ℝ E)}
    (h : S.Deletion p K κ C) (e : K' ⊆ K) : S.Deletion p K' κ C := by
  obtain ⟨c,G,B,hc,mG,mB,t,le⟩ := h
  refine ⟨c,G,B,hc,mG,fun t J hj => mB t J (e hj),t,?_⟩
  filter_upwards [le] with _ he
  exact he.mono fun _ h J hj => h J (e hj)

theorem near_deletion (v : S.stable p V) (pc : 0 ≤ C) (l : κ < S.D p V) :
    ∃ ε : ℝ, 0 < ε ∧ S.Deletion p {J | ‖proj V - proj J‖ ≤ ε} κ C := by
  obtain ⟨a,ka,la⟩ := exists_between l
  obtain ⟨ε,pe,del⟩ := d.block_deletion (singleton_nonempty V) (d.invariant_mean v la) pc ka
  exact ⟨ε,pe,restrict_deletion del (fun _ e => fits_near v e)⟩

theorem invariant_deletion (v : S.stable p V) (pc : 0 ≤ C) (l : κ < S.D p V) :
    S.Deletion p {V} κ C := by
  obtain ⟨ε,pe,del⟩ := d.near_deletion v pc l
  exact restrict_deletion del (singleton_subset_iff.mpr (by simp [pe.le]))

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! A soft deficit test for domination. It avoids selecting heavy
cells and remains valid when a dominated law assigns zero mass to
some cells of the reference measure. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

variable {a : ℝ} (v : I → ℝ)

def shortfall (a q : ℝ) := if q = 0 then 0 else max 0 (a + Real.log q)

theorem shortfall_bounds (pa : 0 ≤ a) {q : ℝ} (pq : q ∈ Icc (0:ℝ) 1) :
    shortfall a q ∈ Icc 0 a := by
  unfold shortfall
  split
  · exact ⟨le_rfl,pa⟩
  exact ⟨le_max_left _ _,max_le pa
    (add_le_of_nonpos_right (Real.log_nonpos pq.1 pq.2))⟩

theorem shortfall_point (pa : 0 ≤ a) {q r : ℝ} (pq : q ∈ Icc (0:ℝ) 1)
    (le : r ≤ Real.exp (-a)) : r * shortfall a q ≤ q := by
  apply (mul_le_mul_of_nonneg_right le (shortfall_bounds pa pq).1).trans
  by_cases z : q = 0
  · simp [shortfall,z]
  have p := lt_of_le_of_ne pq.1 (Ne.symm z)
  rw [shortfall,if_neg z]
  have h : max 0 (a+Real.log q) ≤ Real.exp (a+Real.log q) :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (a+Real.log q)])
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,neg_add_cancel_left,Real.exp_log p]

theorem shortfall_int {ν : Measure Ω} [IsFiniteMeasure ν] (X : Report Ω I) (pa : 0 ≤ a)
    (pv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => shortfall a (v (X x))) ν :=
  (integrable_const a).mono_nonneg (X.measurable (fun i => shortfall a (v i))).aestronglyMeasurable
    (ae_of_all _ fun _ => (shortfall_bounds pa (pv _)).1)
      (ae_of_all _ fun _ => (shortfall_bounds pa (pv _)).2)

theorem shortfall_bound {ν : Measure Ω} [IsFiniteMeasure ν] (X : Report Ω I) (pa : 0 ≤ a)
    (pv : ∀ i, v i ∈ Icc (0:ℝ) 1) (tv : HasSum v 1)
    (le : ∀ i, mass ν X i ≤ Real.exp (-a)) :
    (∫ x, shortfall a (v (X x)) ∂ν) ≤ 1 :=
  hasSum_le (fun i => shortfall_point pa (pv i) (le i))
    (X.sum (g := fun i => shortfall a (v i)) (shortfall_int v X pa pv)) tv

theorem shortfall_lower (c : FiniteCost μ X) (pa : 0 ≤ a) :
    a - (∫ x, shortfall a (mass μ X (X x)) ∂μ) ≤ H μ X * Real.log 2 := by
  have i := shortfall_int (ν := μ) (mass μ X) X pa
    (fun i => ⟨nn _ _ i,measureReal_le_one⟩)
  have h : ∀ᵐ x ∂μ, a - shortfall a (mass μ X (X x)) ≤ info μ X x * Real.log 2 := by
    filter_upwards [live μ X] with x hx
    rw [shortfall,if_neg hx.ne',info,bits,div_mul_cancel₀ _ log_two_pos.ne']
    linarith [le_max_right (0:ℝ) (a+Real.log (mass μ X (X x)))]
  have t := integral_mono_ae ((integrable_const a).sub i)
    ((show Integrable _ _ from c).mul_const (Real.log 2)) h
  rwa [integral_sub' (integrable_const a) i,integral_const,probReal_univ,one_smul,
    integral_mul_const] at t

end Report

end CutOverlaps.History.Junction
end

/-! A common retained mass estimate gives a quantitative entropy
lower bound on every dominated law. No lower density bound is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

variable {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ} [IsProbabilityMeasure ν]
    {F : Ω → Δ} {R : Report Δ I} {G : Set Ω} {C a : ℝ}

theorem held (m : Measurable F) (c : FiniteCost ν R) (pa : 0 ≤ a) (pc : 0 ≤ C)
    (h : ν ≤ ENNReal.ofReal C • μ.map F) (g : MeasurableSet G)
    (ok : ∀ i, μ.real (G ∩ F ⁻¹' R.fibre i) ≤ Real.exp (-a)) :
    a - C * (1 + μ.real Gᶜ * a) ≤ H ν R * Real.log 2 := by
  let v := mass ν R
  have pv : ∀ i, v i ∈ Icc (0:ℝ) 1 := fun _ => ⟨nn _ _ _,measureReal_le_one⟩
  let d := fun x => shortfall a (v (R x))
  have pos : ∀ x, 0 ≤ d x := fun _ => (shortfall_bounds pa (pv _)).1
  have md : Measurable d := R.measurable (fun i => shortfall a (v i))
  have im : Integrable d (μ.map F) := shortfall_int v R pa pv
  have b := integral_mono_measure h (ae_of_all _ pos) (im.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal pc,smul_eq_mul,integral_map
    m.aemeasurable md.aestronglyMeasurable] at b
  have i : Integrable (fun x => d (F x)) μ := shortfall_int v (R.pull m) pa pv
  rw [←integral_add_compl g i] at b
  have a1 : (∫ x in G, d (F x) ∂μ) ≤ 1 := by
    refine shortfall_bound v (R.pull m) pa pv (Report.total ν R) ?_
    intro i
    rw [mass,Measure.real_def,Measure.restrict_apply ((R.pull m).fibre_m _),inter_comm]
    exact ok i
  have a2 : (∫ x in Gᶜ, d (F x) ∂μ) ≤ μ.real Gᶜ * a := by
    apply (integral_mono i.restrict (integrable_const a)
      (fun _ => (shortfall_bounds pa (pv _)).2)).trans_eq
    rw [setIntegral_const,smul_eq_mul]
  exact (sub_le_sub le_rfl (b.trans (mul_le_mul_of_nonneg_left
    (add_le_add a1 a2) pc))).trans (shortfall_lower c pa)

end Report

end CutOverlaps.History.Junction
end

/-! From the fresh-past events to a retained part of the original
path law, uniformly for all target projections. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Law

theorem transfer_fresh {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {p : Law A} {U : Set (Path A)} {b : ℝ} (m : MeasurableSet U)
    (pb : 0 ≤ b) (h : ∀ᵐ z ∂p.pasts, (p.fresh z).real U ≤ b) : p.μ.real U ≤ b := by
  have a : p.μ U = ∫⁻ z, p.fresh z U ∂p.pasts := by
    rw [←p.regroup,Measure.bind_apply m (ProbabilityTheory.Kernel.aemeasurable _)]
  have u : (∫⁻ z, p.fresh z U ∂p.pasts) ≤ ∫⁻ _z, ENNReal.ofReal b ∂p.pasts := by
    apply lintegral_mono_ae
    filter_upwards [h] with z hz
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) pb).mpr hz
  rw [lintegral_const,measure_univ,mul_one] at u
  rw [Measure.real_def,a]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top u).trans_eq (ENNReal.toReal_ofReal pb)

end Law

namespace Similarities
open Mesh Report
variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {K : Set (Submodule ℝ E)} {κ : ℝ}

theorem retained (h : S.Deletion p K κ (Mesh.width E)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ t : ℝ in atTop, ∀ V ∈ K, ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real Gᶜ ≤ e t ∧
      ∀ i, p.μ.real (G ∩ S.project V ⁻¹' (cell E t).fibre i) ≤ Real.exp (-(κ*t)) := by
  obtain ⟨c,H,B,hc,mH,mB,l,t⟩ := h
  have q := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  have u := l.add q
  rw [add_zero] at u
  refine ⟨_,u,?_⟩
  filter_upwards [t] with t ht
  intro V hV
  have m := (mH t).1.diff (mB t V hV).1
  refine ⟨_,m,?_,?_⟩
  · refine (measureReal_mono (s₂ := (H t)ᶜ ∪ B t V) ?_ (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (Law.transfer_fresh
        (mB t V hV).1 (Real.exp_pos _).le (ht.mono fun _ hz => (hz _ hV).1))))
    intro x hx
    exact or_iff_not_imp_left.mpr fun e => by
      by_contra w
      exact hx ⟨not_not.mp e,w⟩
  intro i
  refine Law.transfer_fresh (m.inter ((S.project_m V) ((cell E t).fibre_m i))) (Real.exp_pos _).le ?_
  filter_upwards [ht] with z hz
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((hz V hV).2 (center t i))
  intro x hx
  refine ⟨hx.1,?_⟩
  have g := close t (S.project V x)
  rwa [show key t (S.project V x) = i from hx.2] at g

end Similarities

end CutOverlaps.History.Junction
end

/-! Neighborhood entropy is uniform over each fixed density budget.
The neighborhood itself was chosen without using that budget. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

variable {κ α C : ℝ} {K : Set (Submodule ℝ E)}

omit [Nonempty A] [Countable A] [MeasurableSingletonClass A] in
theorem projected_grid (W : Submodule ℝ E) {ν : Measure E} [IsProbabilityMeasure ν]
    (e : ν ≤ ENNReal.ofReal C • S.measure p) (t : ℝ) :
    FiniteCost (ν.map (proj W)) (cell E t) ∧
      ν.map (proj W) ≤ ENNReal.ofReal C • p.μ.map (S.project W) := by
  have m := (proj W).continuous.measurable
  have a := Measure.map_mono e m
  rw [Measure.map_smul] at a
  refine ⟨?_,by simpa only [Similarities.measure,Measure.map_map m S.measurable] using a⟩
  have ac : ν.map (proj W) ≪ (S.measure p).map (proj W) :=
    (Measure.absolutelyContinuous_of_le a).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  haveI : IsProbabilityMeasure (ν.map (proj W)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  obtain ⟨R,r,h⟩ := d.mesh_support W
  exact (grid_bound r (ac.ae_le h) t).1

theorem deleted_floor (del : S.Deletion p K κ (Mesh.width E)) (pk : 0 ≤ κ)
    (l : α < κ) (pc : 0 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ W ∈ K, ∀ ν : Measure E, IsProbabilityMeasure ν →
      ν ≤ ENNReal.ofReal C • S.measure p → α * t ≤ Mesh.H (ν.map (proj W)) t := by
  obtain ⟨e,lim,ev⟩ := retained del
  have b := (((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id).add
    (lim.mul_const κ)).const_mul C
  rw [zero_mul,add_zero,mul_zero] at b
  filter_upwards [eventually_gt_atTop (0:ℝ),ev,b.eventually_lt_const (sub_pos.mpr l)]
    with t pt ht bt
  intro W hW ν i le
  obtain ⟨G,mG,ge,ev⟩ := ht W hW
  obtain ⟨v,e⟩ := d.projected_grid W le t
  haveI : IsProbabilityMeasure (ν.map (proj W)) :=
    Measure.isProbabilityMeasure_map (proj W).continuous.measurable.aemeasurable
  refine le_trans ?_ (Report.held (S.project_m W) v (mul_nonneg pk pt.le) pc e mG ev)
  have c := mul_lt_mul_of_pos_right bt pt
  have x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ge
    (mul_nonneg pk pt.le)) pc
  rw [id_eq,mul_assoc,add_mul,div_mul_cancel₀ _ pt.ne'] at c
  linarith only [c,x]

theorem near_entropy (v : S.stable p V) (l : α < S.D p V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 0 ≤ C → ∀ᶠ t : ℝ in atTop,
      ∀ W : Submodule ℝ E, ‖proj V - proj W‖ ≤ ε →
      ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≤ ENNReal.ofReal C • S.measure p →
        α * t ≤ Mesh.H (ν.map (proj W)) t := by
  by_cases u : α ≤ 0
  · refine ⟨1,one_pos,fun C _ => ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t pt
    intro W _ ν _ _
    haveI : IsProbabilityMeasure (ν.map (proj W)) :=
      Measure.isProbabilityMeasure_map (proj W).continuous.measurable.aemeasurable
    exact (mul_nonpos_of_nonpos_of_nonneg u pt).trans (Mesh.H_nonneg _ _)
  obtain ⟨a,k,h⟩ := exists_between l
  obtain ⟨ε,pe,del⟩ := d.near_deletion v (Mesh.width_pos E).le h
  exact ⟨ε,pe,fun _ pc => d.deleted_floor del ((lt_of_not_ge u).trans k).le k pc⟩

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Submodularity for countable reports of finite entropy. We will
use only the inequality, retaining a bounded grid ambiguity. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

variable {K : Type*} [Countable K] {Z : Report Ω K}
    [StandardBorelSpace Ω] [Nonempty Ω]

theorem submodular (x : FiniteCost μ X) (y : FiniteCost μ Y) (z : FiniteCost μ Z) :
    H μ (X.pair Y) + H μ Z ≤ H μ (X.pair Z) + H μ (Y.pair Z) := by
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSpace K := ⊤
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  letI := upgradeStandardBorel J
  letI := upgradeStandardBorel K
  have mt : Measurable (Y.pair Z).read := (Y.measurable id).prodMk (Z.measurable id)
  have mz : Measurable Z.read := Z.measurable id
  let T := Conditional.given μ mt
  let U := Conditional.given μ mz
  have e : T.entropy X ≤ U.entropy X := by
    apply T.refine U X x
    exact T.fibre.mono fun _ h => h.mono fun _ e => congrArg Prod.snd e
  have yz := (combined y z).1
  have a : H μ (X.pair (Y.pair Z)) = H μ (Y.pair Z) + T.entropy X :=
    (Conditional.plain μ).chain T X _ x yz (fun _ _ => by simp)
  have b : H μ (X.pair Z) = H μ Z + U.entropy X :=
    (Conditional.plain μ).chain U X _ x z (fun _ _ => by simp)
  have h := (finer (Y := X.pair Y) (combined x yz).1 (ae_of_all _ fun _ =>
    ae_of_all _ fun _ v => congrArg (fun i : I × J × K => (i.1,i.2.1)) v)).2
  linarith only [a,b,e,h]

end Report

end CutOverlaps.History.Junction
end

/-! Orthogonal coordinates for a one-dimensional enlargement. We work
inside the original ambient space even for a proper carrier. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
namespace Views
open Similarities Mesh Report Module
variable {V W U J : Submodule ℝ E} {a b c t R : ℝ} {x y z v : E}

def plus (W : Submodule ℝ E) (x : E) := W ⊔ ℝ ∙ x

omit [FiniteDimensional ℝ E] in
theorem below : W ≤ plus W x := le_sup_left

omit [FiniteDimensional ℝ E] in
theorem added : x ∈ plus W x := (le_sup_right : ℝ ∙ x ≤ plus W x)
  (Submodule.mem_span_singleton_self x)

omit [FiniteDimensional ℝ E] in
theorem into (l : W ≤ V) (h : x ∈ V) : plus W x ≤ V :=
  sup_le l ((Submodule.span_singleton_le_iff_mem _ _).mpr h)

theorem rank_step (h : x ∉ W) : finrank ℝ (plus W x) = finrank ℝ W + 1 := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ x)
  have d : Disjoint W (ℝ ∙ x) := Submodule.disjoint_span_singleton.mpr (fun q : x ∈ W => (h q).elim)
  have z : x ≠ 0 := fun e => h (e.symm ▸ W.zero_mem)
  rw [show W ⊓ (ℝ ∙ x) = ⊥ from d.eq_bot, finrank_bot,add_zero,finrank_span_singleton z] at a
  exact a

theorem along (W : Submodule ℝ E) (x : E) : x - proj W x ∈ W := by
  rw [proj,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
  exact W.starProjection_apply_mem _

theorem across (W : Submodule ℝ E) (x : E) : proj W x ∈ Wᗮ :=
  Wᗮ.starProjection_apply_mem _

theorem identity_on (h : x ∈ Wᗮ) : proj W x = x :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem compose (l : W ≤ V) (x : E) : proj V (proj W x) = proj V x := by
  symm
  exact projection_eq.mpr (l (along _ _))

theorem contracted (l : W ≤ V) (x y : E) :
    dist (proj V x) (proj V y) ≤ dist (proj W x) (proj W y) := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,←compose l]
  exact projection_bound _ _

theorem orthogonal_pair (h : x ∈ Wᗮ) (y : E) : ⟪x,proj W y⟫ = ⟪x,y⟫ := by
  have e := (W.mem_orthogonal' _).mp h _ (along W y)
  rwa [inner_sub_right,sub_eq_zero,eq_comm] at e

theorem decompose (x : E) (v : E) :
    proj (plus W v) x = proj W x - (⟪proj W v,x⟫ / ‖proj W v‖^2) • proj W v := by
  let a := ⟪proj W v,x⟫ / ‖proj W v‖^2
  let u := proj W x - a • proj W v
  have hu : u ∈ Wᗮ := Wᗮ.sub_mem (across _ _) (Wᗮ.smul_mem a (across _ _))
  have hv : ⟪v,u⟫ = 0 := by
    rw [real_inner_comm,←orthogonal_pair hu,real_inner_comm]
    unfold u a
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,orthogonal_pair
      (across W v)]
    by_cases e : proj W v = 0
    · simp [e]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr e))).symm
  have e : u ∈ (plus W v)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_add_left,real_inner_smul_left,hv,(W.mem_orthogonal _).mp hu _ hy,mul_zero,add_zero]
  change proj (plus W v) x = u
  refine Eq.trans (projection_eq.mpr (show x-u ∈ plus W v from ?_)) (identity_on e)
  have b : proj W v ∈ plus W v := by
    rw [proj,Submodule.starProjection_orthogonal_val]
    exact (plus W v).sub_mem added (below (W.starProjection_apply_mem _))
  rw [show x-u = (x-proj W x)+a • proj W v by unfold u; abel]
  exact (plus W v).add_mem (below (along W x)) ((plus W v).smul_mem _ b)

end Views

end CutOverlaps.History.Junction
end

/-! Uniform persistence of an independent direction and continuity of
the enlarged kernel, using one explicit rank-one update. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
namespace Views
open Similarities Mesh Report Module
variable {V W U J : Submodule ℝ E} {a b c t R : ℝ} {x y z v : E}

def enlarged (P : E →L[ℝ] E) (v : E) :=
  P - (‖P v‖ ^ 2)⁻¹ • (innerSL ℝ (P v)).smulRight (P v)

theorem enlarged_proj (V : Submodule ℝ E) (v : E) :
    enlarged (proj V) v = proj (plus V v) := by
  ext z
  rw [enlarged,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul,inv_mul_eq_div,decompose]

omit [FiniteDimensional ℝ E] in
theorem enlarged_continuous {P : E →L[ℝ] E} (h : P v ≠ 0) :
    ContinuousAt (fun z : (E →L[ℝ] E) × E => enlarged z.1 z.2) (P,v) := by
  have a := (continuous_fst (X := E →L[ℝ] E) (Y := E)).clm_apply continuous_snd
  have b := (innerSL ℝ (E := E)).continuous.comp a
  have c := ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp b).clm_apply a
  exact continuousAt_fst.sub ((((a.norm.pow 2).continuousAt).inv₀
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).smul c.continuousAt)

theorem robust (h : x ∉ V) (pa : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ U : Submodule ℝ E, ‖proj V - proj U‖ ≤ b →
      ∀ y, dist x y ≤ b → ‖proj V x‖/2 ≤ ‖proj U y‖ ∧
        ‖proj (plus V x) - proj (plus U y)‖ ≤ a := by
  have ne : proj V x ≠ 0 := fun e => h (projection_kill.mp e)
  have pos := norm_pos_iff.mpr ne
  let p := (proj V,x)
  have a₁ : ∀ᶠ z : (E →L[ℝ] E) × E in 𝓝 p, ‖proj V x‖/2 < ‖z.1 z.2‖ :=
    (continuous_fst.clm_apply continuous_snd).norm.continuousAt.tendsto.eventually_const_lt
      (show ‖proj V x‖/2 < ‖p.1 p.2‖ from half_lt_self pos)
  have a₂ : ∀ᶠ z : (E →L[ℝ] E) × E in 𝓝 p,
      dist (enlarged z.1 z.2) (enlarged p.1 p.2) < a :=
    (enlarged_continuous ne).eventually (Metric.ball_mem_nhds _ pa)
  obtain ⟨b,hb,e⟩ := Metric.mem_nhds_iff.mp (a₁.and a₂)
  refine ⟨b/2,half_pos hb,fun U hu y hy => ?_⟩
  have q : (proj U,y) ∈ Metric.ball p b := by
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff,dist_eq_norm]
    exact ⟨hu.trans_lt (half_lt_self hb),hy.trans_lt (half_lt_self hb)⟩
  have t := e q
  refine ⟨t.1.le,?_⟩
  rw [←dist_eq_norm,dist_comm,←enlarged_proj,←enlarged_proj]
  exact t.2.le

end Views

end CutOverlaps.History.Junction
end
