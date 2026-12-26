import CutOverlaps.JunctionCrossings

/-! The conditional relative entropy increment is the row price.
All public numerical quantities below are in nats. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

def price (μ : Measure Ω) (X : Report Ω I) := H μ X * Real.log 2

def shock (μ : Measure Ω) (X : Report Ω I) (x : Ω) := info μ X x * Real.log 2

def drift (μ : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (x : Ω) :=
  shock μ X x - shock μ Y x

def toll (μ ν : Measure Ω) (X : Report Ω I) (Y : Report Ω J) :=
  (∫ x, drift μ X Y x ∂ν) - (price ν X - price ν Y)

structure Ready (μ ν : Measure Ω) (X : Report Ω I) : Prop where
  empirical : FiniteCost ν X
  actual : Integrable (info μ X) ν
  supported : ∀ᵐ x ∂ν, 0 < mass μ X (X x)

omit [Countable I] [IsProbabilityMeasure μ] in
theorem shock_eq (μ : Measure Ω) (X : Report Ω I) (x : Ω) :
    shock μ X x = -Real.log (mass μ X (X x)) := by
  rw [shock,info,bits,div_mul_cancel₀ _ log_two_pos.ne']

omit [Countable I] [Countable J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem drift_integrable (i : Integrable (info μ X) ν) (j : Integrable (info μ Y) ν) :
    Integrable (drift μ X Y) ν := (i.mul_const _).sub (j.mul_const _)

omit [Countable I] [Countable J] [IsProbabilityMeasure μ] in
theorem total_drift (i : FiniteCost μ X) (j : FiniteCost μ Y) :
    (∫ x, drift μ X Y x ∂μ) = price μ X - price μ Y := by
  unfold drift shock price H
  rw [integral_sub ((show Integrable _ _ from i).mul_const _)
    ((show Integrable _ _ from j).mul_const _),integral_mul_const,integral_mul_const]

omit [Countable I] [Countable J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem log_odds {x : Ω} (a : 0 < mass ν X (X x)) (b : 0 < mass ν Y (Y x))
    (c : 0 < mass μ X (X x)) (d : 0 < mass μ Y (Y x)) :
    0 < odds μ ν X Y x ∧
    -Real.log (odds μ ν X Y x) = drift μ X Y x - drift ν X Y x := by
  unfold odds drift
  refine ⟨by positivity,?_⟩
  simp only [shock_eq,Real.log_div (mul_pos c (div_pos b d)).ne' a.ne',
    Real.log_mul c.ne' (div_pos b d).ne',Real.log_div b.ne' d.ne']
  ring

end Forecast

end CutOverlaps.History.Junction
end

/-! A one-sided variational bound. We tilt by the indicator of
an arbitrary set of fine labels and lose only a quadratic term. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

theorem tilt {a δ : ℝ} (p : 0 < a) (d : 0 ≤ δ) :
    δ ≤ -Real.log a + (a - 1) + δ^2 + δ*a := by
  have u : 0 < 1+δ := by positivity
  have e := Real.log_le_sub_one_of_pos (mul_pos p u)
  rw [Real.log_mul p.ne' u.ne'] at e
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr u)
  rw [Real.log_inv] at l
  have r : δ - δ^2 ≤ 1 - (1+δ)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ u]
    nlinarith only [pow_nonneg d 3]
  linarith only [e,l,r]

theorem test (h : nest X Y) (c : Ready μ ν X) (d : Ready μ ν Y)
    (B : Set I) {δ : ℝ} (pd : 0 ≤ δ) :
    δ * ν.real (X ⁻¹' B) ≤ toll μ ν X Y + δ^2 +
      δ * ∫ x, expect μ Y (X ⁻¹' B) (Y x) ∂ν := by
  let A := X ⁻¹' B
  have m : MeasurableSet A := X.observe (· ∈ B)
  have a := drift_integrable c.actual d.actual
  have b := drift_integrable (μ := ν) (ν := ν) c.empirical d.empirical
  obtain ⟨j,jl⟩ := limit (μ := μ) (ν := ν) h
  obtain ⟨k,kl⟩ := weighted (μ := μ) (ν := ν) h B
  have o : Integrable (fun x => odds μ ν X Y x - 1) ν := j.sub (integrable_const 1)
  have dif : Integrable (fun x => drift μ X Y x - drift ν X Y x) ν := a.sub b
  have e := dif.add o
  let F := fun x => drift μ X Y x - drift ν X Y x + (odds μ ν X Y x - 1)
  have it : Integrable F ν := e
  have p : ∀ᵐ x ∂ν, δ * A.indicator (1:Ω → ℝ) x ≤
      (F x + δ^2) + δ * A.indicator (odds μ ν X Y) x := by
    filter_upwards [c.supported,d.supported,live ν X,live ν Y] with x xc xd px py
    obtain ⟨pos,eq⟩ := log_odds px py xc xd
    unfold F
    rw [←eq]
    by_cases l : x ∈ A
    · rw [Set.indicator_of_mem l,Set.indicator_of_mem l,Pi.one_apply,mul_one]
      exact tilt pos pd
    rw [Set.indicator_of_notMem l,Set.indicator_of_notMem l]
    linarith only [Real.log_le_sub_one_of_pos pos,sq_nonneg δ]
  have u : Integrable (fun x => F x + δ^2) ν := it.add (integrable_const _)
  have r := integral_mono_ae (((integrable_const (1:ℝ)).indicator m).const_mul _)
    (u.add (k.const_mul _)) p
  simp only [Pi.add_apply] at r
  rw [integral_const_mul,integral_indicator m,setIntegral_const,smul_eq_mul,mul_one,
    integral_add u (k.const_mul _),
    integral_add it (integrable_const _),integral_const_mul,integral_indicator (show MeasurableSet (X ⁻¹' B) from m),
    integral_const,probReal_univ,one_smul] at r
  unfold F at r
  rw [integral_add dif o,integral_sub a b,total_drift c.empirical d.empirical,
    integral_sub j (integrable_const _),integral_const,probReal_univ,one_smul] at r
  unfold toll
  exact r.trans (add_le_add (add_le_add (add_le_of_nonpos_right
    (sub_nonpos.mpr jl)) le_rfl) (mul_le_mul_of_nonneg_left kl pd))

end Forecast

end CutOverlaps.History.Junction
end

/-! A single upper bound, valid for all fine events at once,
replaces the choice of a coupling between the two conditional laws. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

theorem nonneg (h : nest X Y) (c : Ready μ ν X) (d : Ready μ ν Y) :
    0 ≤ toll μ ν X Y := by simpa using test h c d ∅ (δ := 0) le_rfl

def Safe (μ ν : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (δ : ℝ) : Prop :=
  ∀ B : Set I, ν.real (X ⁻¹' B) ≤ (∫ x, expect μ Y (X ⁻¹' B) (Y x) ∂ν) + 2*δ

theorem safe (h : nest X Y) (c : Ready μ ν X) (d : Ready μ ν Y)
    {δ : ℝ} (pd : 0 < δ) (cheap : toll μ ν X Y ≤ δ^2) : Safe μ ν X Y δ := by
  intro B
  apply (mul_le_mul_iff_right₀ pd).mp
  linarith only [cheap,test h c d B pd.le]

omit [Countable J] in
theorem complement (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Report Ω J)
    {B : Set Ω} (m : MeasurableSet B) (j : J) :
    expect μ Y B j + expect μ Y Bᶜ j ≤ 1 := by
  rw [expect,expect,←add_div,←measureReal_union (disjoint_left.mpr fun _ h g => g.2 h.2)
    ((Y.fibre_m j).inter m.compl),←inter_union_distrib_left,union_compl_self,inter_univ]
  rcases (nn μ Y j).eq_or_lt with e|l
  · simp [←e]
  exact (div_le_one l).mpr le_rfl

def Similar (ν ρ : Measure Ω) (Y : Report Ω J) (ε : ℝ) : Prop :=
  ∀ g : J → ℝ, (∀ j, g j ∈ Icc (0:ℝ) 1) →
    (∫ x, g (Y x) ∂ν) ≤ (∫ x, g (Y x) ∂ρ) + ε

omit [IsProbabilityMeasure ν] in
theorem compare {ρ : Measure Ω} [IsProbabilityMeasure ρ] {δ ε : ℝ}
    (l : Safe μ ν X Y δ) (r : Safe μ ρ X Y δ)
    (s : Similar ν ρ Y ε) (B : Set I) :
    ν.real (X ⁻¹' B) ≤ ρ.real (X ⁻¹' B) + ε + 4*δ := by
  have m : MeasurableSet (X ⁻¹' B) := X.observe (· ∈ B)
  have a := bounded (ν := ρ) (Y := Y) (values μ Y (X ⁻¹' B))
  have b := bounded (ν := ρ) (Y := Y) (values μ Y (X ⁻¹' B)ᶜ)
  have u := integral_mono (a.add b) (integrable_const (1:ℝ)) (fun x =>
    complement μ Y m (Y x))
  simp only [Pi.add_apply] at u
  rw [integral_add a b,integral_const,probReal_univ,one_smul] at u
  have q := r Bᶜ
  rw [preimage_compl,measureReal_compl m,probReal_univ] at q
  linarith only [u,q,l B,s _ (values μ Y (X ⁻¹' B))]

end Forecast

end CutOverlaps.History.Junction
end

/-! Mean information about the stopped prefix pays for every
failure of the common forecast on the same window. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

variable {Z : Type*} [MeasurableSpace Z] {π : Measure Z} [IsProbabilityMeasure π]
  {κ : ProbabilityTheory.Kernel Z Ω} [IsMarkovKernel κ]

def remaining (μ : Measure Ω) (π : Measure Z) (κ : ProbabilityTheory.Kernel Z Ω)
    (X : Report Ω I) := price μ X - ∫ z, price (κ z) X ∂π

omit [IsProbabilityMeasure π] in
theorem ae_ready (m : κ ∘ₘ π = μ) (c : FiniteCost μ X) :
    ∀ᵐ z ∂π, Ready μ (κ z) X := by
  have a : ∀ᵐ z ∂π, ∀ᵐ x ∂κ z, 0 < mass μ X (X x) :=
    Measure.ae_ae_of_ae_comp (by rw [m]; exact live _ _)
  filter_upwards [a,(kernel_mean m c).1,(cost_on_kernel m c).1] with z e f g
  exact ⟨g.1,f,e⟩

omit [IsProbabilityMeasure π] in
theorem price_int (m : κ ∘ₘ π = μ) (c : FiniteCost μ X) :
    Integrable (fun z => price (κ z) X) π := (cost_on_kernel m c).2.1.mul_const _

omit [Countable I] in
theorem price_nn (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    0 ≤ price μ X := mul_nonneg (integral_nonneg fun _ => bits_nn _ _ _) log_two_pos.le

omit [IsProbabilityMeasure π] in
theorem bill (m : κ ∘ₘ π = μ) (c : FiniteCost μ X) (d : FiniteCost μ Y) :
    Integrable (fun z => toll μ (κ z) X Y) π ∧
      (∫ z, toll μ (κ z) X Y ∂π) = remaining μ π κ X - remaining μ π κ Y := by
  have i := (kernel_mean m (drift_integrable (μ := μ) (ν := μ) c d)).2
  have j := price_int m c
  have k := price_int m d
  have l : Integrable (fun z => price (κ z) X - price (κ z) Y) π := j.sub k
  refine ⟨i.1.sub l,?_⟩
  unfold toll remaining
  rw [integral_sub i.1 l,integral_sub j k,i.2,total_drift c d]
  ring

theorem penalty (m : κ ∘ₘ π = μ) (h : nest X Y)
    (c : FiniteCost μ X) (d : FiniteCost μ Y) {δ : ℝ} (pd : 0 < δ) :
    δ^2 * π.real {z | ¬ Safe μ (κ z) X Y δ} ≤ remaining μ π κ X - remaining μ π κ Y := by
  have a := (ae_ready m c).and (ae_ready m d)
  have n : 0 ≤ᵐ[π] fun z => toll μ (κ z) X Y := a.mono fun _ q => nonneg h q.1 q.2
  have e := bill m c d
  rw [←e.2]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg n e.1 (δ^2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [a] with z hz hbad
  exact le_of_not_gt fun l => hbad (safe h hz.1 hz.2 pd l.le)

end Forecast

end CutOverlaps.History.Junction
end

/-! A nested family of observations of the actual projected
point. The same translation is used in physical space at all depths. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

def watch (S : Similarities A E) (W : Submodule ℝ E) (v : E) (u : ℝ) :=
  Mesh.read ((S.project_m W).add_const v) u

theorem nest_watch {l : ℝ} {M : ℕ} (m : 0 < M) (h : Real.exp l = M) :
    nest (watch S W v (u+l)) (watch S W v u) := by
  intro x y e
  funext i
  have a := congrFun e i
  let z := fun x => frame E (S.project W x + v) i
  change ⌊Real.exp (u+l) * z x⌋ = ⌊Real.exp (u+l) * z y⌋ at a
  change ⌊Real.exp u * z x⌋ = ⌊Real.exp u * z y⌋
  rw [Real.exp_add,h,mul_comm (Real.exp u),mul_assoc,mul_assoc] at a
  rw [←Int.natCast_mul_floor_div_cancel m.ne',←Int.natCast_mul_floor_div_cancel
    m.ne' (Real.exp u * z y),a]

theorem watch_close (e : watch S W v t x = watch S W v t y) :
    dist (S.project W x) (S.project W y) ≤ 2 * Mesh.width E * Real.exp (-t) := by
  rw [←dist_add_right (S.project W x) (S.project W y) v]
  have z := close t (S.project W x + v)
  rw [show key t (S.project W x + v) = key t (S.project W y + v) from e] at z
  rw [two_mul,add_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add z (close _ _))

theorem translates (d : IntegrableWords p S) (W : Submodule ℝ E) (v : E) (t : ℝ) :
    FiniteCost p.μ (watch S W v t) ∧
    |Forecast.price p.μ (watch S W v t) - Views.rate (S.measure p) W t| ≤ Mesh.adjust E 0 := by
  rw [Views.rate,←IntegrableWords.path_grid]
  have e := Mesh.change_grid (S.project_m W) ((S.project_m W).add_const v) t t
    (d.grid_finite W t) (ae_of_all _ fun _ => mem_univ _) one_pos
    (fun x _ y _ => by simp)
  simpa only [watch,Forecast.price,sub_self,Real.log_one,add_zero,abs_zero] using e

end Flight

end CutOverlaps.History.Junction
end

/-! A stopped row is a coded similarity image of its conditional
continuation. The prefix is determined at the end, including for delayed crossings. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem trial_shift (p : Law A) (T : Trial A) (x : Path A) :
    MeasurePreserving (shift (T.N x)) (T.rows p x) (p.fresh (T.last x)) := by
  refine ⟨measurable_shift _,?_⟩
  rw [T.row p x,Measure.map_map (measurable_shift _) (measurable_shift _)]
  have e : shift (T.N x) ∘ shift (-(T.N x:ℤ)) = (id : Path A → Path A) :=
    funext (ahead _)
  rw [e,Measure.map_id]

theorem trial_swap (T : Trial A) (p : Law A) (x : Path A) :
    MeasurePreserving (shift (-(T.N x:ℤ))) (p.fresh (T.last x)) (T.rows p x) :=
  ⟨measurable_shift _,(T.row p x).symm⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem trial_codes (p : Law A) (T : Trial A) (S : Similarities A E) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.fresh (T.last x),
      S.Y (shift (-(T.N x:ℤ)) y) = points S.f (chunk (T.N x) x) (S.Y y) := by
  filter_upwards [T.reads p] with x hx
  filter_upwards [(trial_swap T p x).quasiMeasurePreserving.ae hx] with y hy
  rw [S.code.iterate _ (T.N x),hy,ahead]

theorem conditional_grid (d : IntegrableWords p S) (W : Submodule ℝ E) (z : Stream A) (b : ℝ) :
    FiniteCost (p.fresh z) (Mesh.read (S.project_m W) b) ∧
      Forecast.price (p.fresh z) (Mesh.read (S.project_m W) b) =
        Views.rate (S.pointLaw p z) W b := by
  obtain ⟨R,r,h⟩ := d.bounded
  have m : MeasurePreserving (S.project W) (p.fresh z) ((S.pointLaw p z).map (proj W)) :=
    ⟨S.project_m _,(Measure.map_map (proj W).continuous.measurable S.measurable).symm⟩
  haveI : IsProbabilityMeasure ((S.pointLaw p z).map (proj W)) :=
    Measure.isProbabilityMeasure_map (proj W).continuous.measurable.aemeasurable
  have y : Mesh.Bounded (S.pointLaw p z) R := ⟨r.le,(ae_map_iff S.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ h)⟩
  exact ⟨cost_pull m (grid_bound r.le (Views.bounded_map y W).2 b).1,
    congrArg (fun u => u * Real.log 2) (h_pull m (Mesh.cell E b))⟩

end Flight

end CutOverlaps.History.Junction
end

/-! The coarse entropy of a stopped row is bounded at the
threshold itself, independently of the length of the prefix. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def pivot (S : Similarities A E) (W : Submodule ℝ E) (w : List A) := proj W (points S.f w 0)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem exp_cost (S : Similarities A E) (w : List A) :
    Real.exp (-spanCost S w) = Trip.factor S.ρ w := by
  rw [spanCost,neg_neg,Real.exp_log (Trip.factor_pos S.pos _)]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem around_pivot (bound : ∀ x, ‖S.Y x‖ ≤ R) (n : ℕ) (x : Path A)
    (h : u ≤ front S n x) (W : Submodule ℝ E) :
    dist (S.project W x) (pivot S W (chunk n x)) ≤ R * Real.exp (-u) := by
  rw [project,pivot,S.code.iterate x n]
  apply le_trans (b := dist (points S.f (chunk n x) (S.Y (shift n x)))
    (points S.f (chunk n x) 0))
  · rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact projection_bound _ _
  rw [S.multiply,dist_zero_right,mul_comm]
  have r : Trip.factor S.ρ (chunk n x) ≤ Real.exp (-u) := by
    rw [←exp_cost]; exact Real.exp_le_exp.mpr (neg_le_neg h)
  exact mul_le_mul (bound _) r (Trip.factor_pos S.pos _).le ((norm_nonneg _).trans (bound x))

theorem coarse (T : Trial A) (p : Law A) (bound : ∀ x, ‖S.Y x‖ ≤ R) (pr : 0 ≤ R)
    (W : Submodule ℝ E) (v : E) (h : ∀ x, u ≤ front S (T.N x) x) :
    ∀ᵐ x ∂p.μ, Forecast.price (T.rows p x) (watch S W v u) ≤ overhead E R := by
  filter_upwards [T.reads p] with x hx
  let Z : Report (Path A) Unit := Report.point (measurable_const (a := ()))
  let ν := T.rows p x
  have e : info ν Z = fun _ => 0 := by
    funext y
    simp [info,Z,Report.point,Report.mass,Report.fibre,bits]
  have c : FiniteCost ν Z := by rw [FiniteCost,e]; exact integrable_const _
  have h0 : Report.H ν Z = 0 := by simp [Report.H,e]
  let P := pivot S W (chunk (T.N x) x) + v
  have f : ∀ᵐ y ∂ν, dist (S.project W y + v) P ≤ R * Real.exp 0 * Real.exp (-u) := by
    filter_upwards [hx] with y hy
    unfold P
    rw [dist_add_right,Real.exp_zero,mul_one,←hy]
    apply around_pivot bound
    unfold front
    rw [hy]
    exact h x
  have z := (Mesh.predicted ((S.project_m W).add_const v) pr c (fun _ => P)
    (fun _ => 0) (fun _ => le_rfl) (integrable_const _) f).2
  simpa only [h0,zero_mul,zero_add,integral_zero,mul_zero,add_zero] using z

end Flight

end CutOverlaps.History.Junction
end

/-! The conditional fine entropy at a stopped cut. The bound on
its overshoot is a pointwise condition, not a moment assumption. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem fine (d : IntegrableWords p S) (w : S.stable p W) (T : Trial A)
    (u b B : ℝ) (v : E) :
    ∀ᵐ x ∂p.μ, front S (T.N x) x ∈ Icc u (u+B) →
      Views.rate (S.pointLaw p (T.last x)) W b - Mesh.adjust E B ≤
        Forecast.price (T.rows p x) (watch S W v (u+b)) := by
  filter_upwards [trial_codes p T S] with x hx l
  let n := T.N x
  let q := chunk n x
  let m := (S.project_m W).add_const v
  let y := trial_swap T p x
  have i := conditional_grid d W (T.last x) b
  let A₀ : Set (Path A) := {s | S.Y (shift (-(n:ℤ)) s) = points S.f q (S.Y s)}
  have h := Mesh.change_grid (A := A₀) (S.project_m W) (m.comp y.measurable) b (u+b) i.1 hx
    (Trip.factor_pos S.pos q) (fun s hs t ht => by
      change S.Y (shift (-(n:ℤ)) s) = points S.f q (S.Y s) at hs
      change S.Y (shift (-(n:ℤ)) t) = points S.f q (S.Y t) at ht
      change dist (proj W (S.Y (shift (-(n:ℤ)) s)) + v)
        (proj W (S.Y (shift (-(n:ℤ)) t)) + v) = _
      rw [dist_add_right,hs,ht]
      exact step_word w.2 q _ _)
  have r : |u+b-b+Real.log (Trip.factor S.ρ q)| ≤ B := by
    change u ≤ -Real.log (Trip.factor S.ρ q) ∧ -Real.log (Trip.factor S.ρ q) ≤ u+B at l
    rw [abs_le]
    constructor <;> linarith only [l.1,l.2]
  have a := (abs_le.mp h.2).1
  have z : Report.H (p.fresh (T.last x)) (Mesh.read (m.comp y.measurable) (u+b)) =
      Report.H (T.rows p x) (watch S W v (u+b)) := h_pull y (watch S W v (u+b))
  rw [z] at a
  rw [←i.2]
  unfold Forecast.price
  have e := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  unfold Mesh.adjust at a ⊢
  linarith only [a,e]

end Flight

end CutOverlaps.History.Junction
end

/-! Most recentered pasts have a near-optimal entropy at large
depth. Uniformity in the original threshold follows from the crossing bound. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem actual_m (d : IntegrableWords p S) (W : Submodule ℝ E) (b : ℝ) :
    Measurable (fun z => Views.rate (S.pointLaw p z) W b) := by
  rw [←funext (fun z => (conditional_grid d W z b).2)]
  exact (entropy_measurable p.fresh _).mul_const _

theorem rate_good (d : IntegrableWords p S) (w : S.stable p W) (l : κ < S.D p W) :
    Tendsto (fun b : ℝ => p.pasts.real
      {z | Views.rate (S.pointLaw p z) W b < κ * b}) atTop (𝓝 0) := by
  have m := actual_m d W
  let h := Similarities.projected d.bounded w.2
  have l₀ := (MetricFactor.past_grid h d).1
  rw [←D_eq p h] at l₀
  have e (z) (b : ℝ) :
      Mesh.H (MetricFactor.conditioned p (S.project W) z) b =
        Views.rate (S.pointLaw p z) W b := by
    have f : MeasurePreserving (S.project W) (p.fresh z)
        (MetricFactor.conditioned p (S.project W) z) :=
      ⟨S.project_m _,(ProbabilityTheory.Kernel.map_apply p.fresh (S.project_m W) z).symm⟩
    rw [Mesh.H,←Report.h_pull f,←(conditional_grid d W z b).2]
    rfl
  let G := fun b => {x : Path A | κ*b ≤ Views.rate (S.pointLaw p (past x)) W b}
  have a : ∀ᵐ x ∂p.μ, ∀ᶠ b in atTop, x ∈ G b := by
    filter_upwards [ae_of_ae_map past_m.aemeasurable l₀] with x hx
    filter_upwards [hx.eventually_const_lt l,eventually_gt_atTop (0:ℝ)] with b hb pb
    exact ((lt_div_iff₀ pb).mp hb).le.trans_eq (e _ _)
  refine (Clock.eventually_full (G := G) (μ := p.μ) (fun b => measurableSet_le measurable_const
    ((m b).comp past_m)) a).congr (fun b => ?_)
  have f : MeasurePreserving past p.μ p.pasts := ⟨past_m,rfl⟩
  rw [←f.measureReal_preimage (measurableSet_lt (m b) measurable_const).nullMeasurableSet]
  apply congrArg (fun A => p.μ.real A)
  ext x
  simp only [G,mem_preimage,mem_compl_iff,mem_setOf_eq,not_le]

end Flight

end CutOverlaps.History.Junction
end

/-! A lower bound on the average fine entropy. Two exceptional
sets are paid by probability only. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem floor_trial (d : IntegrableWords p S) (w : S.stable p W) (T : Trial A)
    (base : ∀ x, u ≤ front S (T.N x) x) (v : E)
    (late : p.μ.real {x | u+B < front S (T.N x) x} ≤ ε)
    (low : p.μ.real {x | Views.rate (S.pointLaw p (T.last x)) W b < D*b} ≤ ε)
    (allow : κ*b ≤ D*b - Mesh.adjust E B) (pos : 0 ≤ κ*b) :
    (1-2*ε) * (κ*b) ≤ ∫ x, Forecast.price (T.rows p x) (watch S W v (u+b)) ∂p.μ := by
  let U := {x | u+B < front S (T.N x) x}
  let V := {x | Views.rate (S.pointLaw p (T.last x)) W b < D*b}
  let F := (U ∪ V)ᶜ
  have m : MeasurableSet (U ∪ V) :=
    (measurableSet_lt measurable_const (select_m (f := front S) T.meas (front_m S))).union
      (measurableSet_lt ((actual_m d W b).comp T.last_m) measurable_const)
  have l : 1-2*ε ≤ p.μ.real F := by
    rw [measureReal_compl m,probReal_univ,two_mul]
    exact sub_le_sub le_rfl ((measureReal_union_le _ _).trans (add_le_add late low))
  refine (mul_le_mul_of_nonneg_right l pos).trans ?_
  have it := price_int (T.total p) (translates d W v (u+b)).1
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator m.compl]
  apply integral_mono_ae ((integrable_const _).indicator m.compl) it
  filter_upwards [fine d w T u b B v] with x hx
  by_cases e : x ∈ F
  · rw [Set.indicator_of_mem e]
    obtain ⟨a,g⟩ := not_or.mp (show x ∉ U ∪ V from e)
    exact allow.trans ((sub_le_sub (not_lt.mp g) le_rfl).trans (hx ⟨base _,not_lt.mp a⟩))
  rw [Set.indicator_of_notMem e]
  exact price_nn _ _

end Flight

end CutOverlaps.History.Junction
end

/-! Uniform in the starting threshold and translation,
a fixed delay still costs a sublinear loss in conditional entropy. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem mean (d : IntegrableWords p S) (w : S.stable p W) (r : Outbound p S a)
    (j : ℕ) (l : κ < S.D p W) :
    ∀ᶠ b in atTop, ∀ u : ℝ, 0 ≤ u → ∀ v : E,
      κ*b ≤ ∫ x, Forecast.price ((pass r.here u j).rows p x) (watch S W v (u+b)) ∂p.μ := by
  by_cases k : 0 < κ
  · obtain ⟨θ,kt,t⟩ := exists_between l
    obtain ⟨ξ,tx,q⟩ := exists_between t
    let ε := (θ-κ)/(2*θ)
    have pt := k.trans kt
    have pe : 0 < ε := div_pos (sub_pos.mpr kt) (by positivity)
    obtain ⟨B,hb⟩ := (pass_tight r j pe).exists
    obtain ⟨δ,pd,good⟩ := pass_past r pe
    have st := (rate_good d w q).eventually_lt_const pd
    filter_upwards [st,eventually_ge_atTop (Mesh.adjust E B / (ξ-θ)),
      eventually_ge_atTop (0:ℝ)] with b hu high pb u pu v
    have small := good _ (measurableSet_lt (actual_m d W b) (measurable_const (a := ξ*b)))
      hu.le u pu j
    have allow : θ*b ≤ ξ*b - Mesh.adjust E B := by
      linarith only [(div_le_iff₀ (sub_pos.mpr tx)).mp high]
    have e : κ*b = (1-2*ε)*(θ*b) := by
      unfold ε
      field_simp
      ring
    rw [e]
    exact floor_trial d w (pass r.here u j) (pass_lower _ _ _) v (hb _ pu)
      small allow (mul_nonneg pt.le pb)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b pb u _ v
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt k) pb).trans
    (integral_nonneg fun _ => price_nn _ _)

end Flight

end CutOverlaps.History.Junction
end
