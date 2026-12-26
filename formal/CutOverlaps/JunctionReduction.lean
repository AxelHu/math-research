import CutOverlaps.JunctionRateComparison
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The precise remaining case of the dimension formula. The gap
is measured in the actual projected entropy and actual ordinary
rate of the induced system. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

def gap [Countable A] [MeasurableSingletonClass A] [Nonempty A] (S : Similarities A E)
    (p : Law A) : Prop := ∃ W, S.stable p W ∧ W < (S.carrier p).direction ∧
    (∀ U, S.stable p U → W < U → S.D p W < dimension U - dimension W + S.D p U) ∧
    Trip.chi p S.ρ * S.D p W < S.speed p W

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A] {s t : ℕ}
    (S : Similarities A E)

def obstruction (p : Law A) : Prop :=
  ∃ s, ∃ hs : s ∈ p.active,
    letI := Trip.exists_trip hs
    (S.onTrips p s).gap (Trip.induced hs)

def relative (V : Family p S.Y S.f) :=
  sInf (S.scores V (p.state (Classical.choose p.active_ae.exists)))

def return_D (V : Family p S.Y S.f) (hs : s ∈ p.active) :=
  letI := Trip.exists_trip hs
  (S.onTrips p s).D (Trip.induced hs) (V.val s)

theorem relative_least (bd : S.bounded) (clear : ¬ S.obstruction p)
    (V : Family p S.Y S.f) (hs : s ∈ p.active) :
    IsLeast (S.scores V s) (S.return_D V hs) := by
  letI := Trip.exists_trip hs
  have w := (S.trip_plane hs _).mpr (evaluate s hs V).property
  rw [←S.scores_eq hs]
  by_contra h
  obtain ⟨W,_,v,lt,strict,bad⟩ := (S.returns hs bd).strict_gap w h
  exact clear ⟨s,hs,W,v,lt,strict,bad⟩

theorem value (bd : S.bounded) (clear : ¬ S.obstruction p)
    (V : Family p S.Y S.f) (hs : s ∈ p.active) :
    S.relative V = S.return_D V hs := by
  rw [relative,S.common_scores V (Classical.choose_spec p.active_ae.exists) hs]
  exact (S.relative_least bd clear V hs).csInf_eq

end Similarities

end CutOverlaps.History.Junction
end

/-! Lifting the projected dimensions and the conditional laws back
to the original alphabet. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A] {s t : ℕ}

variable (S : Similarities A E) (bd : S.bounded) (clear : ¬ S.obstruction p)
include bd clear

theorem state_dimension (hs : s ∈ p.active) :
    Ball.Hausdorff ((p.atState s).map S.Y) (S.relative (S.bottom p)) := by
  letI := Trip.exists_trip hs
  rw [S.value bd clear _ hs,←S.trip_measure hs]
  exact (S.returns hs bd).exact

theorem state_quotient (V : Family p S.Y S.f) (hs : s ∈ p.active) :
    Ball.Hausdorff (((p.atState s).map S.Y).map (proj (V.val s))) (S.relative V) := by
  letI := Trip.exists_trip hs
  rw [S.value bd clear V hs,←S.trip_measure hs]
  exact (S.returns hs bd).projected ((S.trip_plane hs _).mpr (evaluate s hs V).property)

omit bd clear [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem fibre_congr {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (eq : μ = ν)
    {g : E → E} {b : ℝ} (h : Density.Fibre μ g b) : Density.Fibre ν g b := by
  subst ν
  exact h

theorem state_fibres (V : Family p S.Y S.f) (hs : s ∈ p.active) :
    Density.Fibre ((p.atState s).map S.Y) (proj (V.val s))
      (S.relative (S.bottom p) - S.relative V) := by
  letI := Trip.exists_trip hs
  rw [S.value bd clear V hs,S.value bd clear (S.bottom p) hs]
  apply fibre_congr (S.trip_measure hs)
  exact ((S.returns hs bd).fibres
    ((S.trip_plane hs _).mpr (evaluate s hs V).property)).mono fun _ h => h.pointwise

theorem state_ambient (t : ∀ a, direction (S.f a) V = V) (hs : s ∈ p.active) :
    Ball.Hausdorff (((p.atState s).map S.Y).map (proj V)) (S.relative (intersection p t)) ∧
    Density.Fibre ((p.atState s).map S.Y) (proj V)
      (S.relative (S.bottom p) - S.relative (intersection p t)) := by
  letI := Trip.exists_trip hs
  have a := (S.returns hs bd).ambient (stable_trip t p s)
  rw [S.trip_carrier hs] at a
  rw [S.value bd clear _ hs,S.value bd clear (S.bottom p) hs]
  unfold return_D
  rw [intersection_active t hs]
  exact ⟨by rw [←S.trip_measure hs]; exact a.1,fibre_congr (S.trip_measure hs) a.2⟩

end Similarities

end CutOverlaps.History.Junction
end

/-! Original finite-source conclusions, reduced to an explicit
strict-gap obstruction on an actual first-return system. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A] {s t : ℕ}

def candidates (S : Similarities A E) (p : Law A) (s : ℕ) :=
  {r | ∃ V : Family p S.Y S.f, dimension (V.val s) + S.rate V / Trip.chi p S.ρ = r}

omit [Nonempty A] in
theorem all_scores (S : Similarities A E) (p : Law A) (s : ℕ) :
    S.scores (S.bottom p) s = S.candidates p s := by
  ext r
  have z : dimension ((S.bottom p).val s) = 0 := by
    change dimension (⊥ : Submodule ℝ E) = 0
    simp [dimension]
  simp only [scores,candidates,mem_setOf_eq,z,sub_zero]
  apply exists_congr
  intro V
  exact and_iff_right (show S.bottom p ≤ V from fun _ => bot_le)

structure Conclusion (S : Similarities A E) (p : Law A) : Prop where
  rate : ∀ V : Family p S.Y S.f, Tendsto
    (fun n : ℕ => (S.scheme V).charge p.μ n * Real.log 2 / n) atTop (𝓝 (S.rate V))
  exact : Ball.Hausdorff (S.measure p) (S.relative (S.bottom p))
  least : ∀ s ∈ p.active,
    IsLeast (S.candidates p s) (S.relative (S.bottom p))
  relative : ∀ (V : Family p S.Y S.f) (s : ℕ), s ∈ p.active →
    IsLeast (S.scores V s) (S.relative V) ∧
    Ball.Hausdorff (((p.atState s).map S.Y).map (proj (V.val s))) (S.relative V) ∧
    Density.Fibre ((p.atState s).map S.Y) (proj (V.val s))
      (S.relative (S.bottom p) - S.relative V)
  ambient : ∀ (V : Submodule ℝ E) (t : ∀ a, direction (S.f a) V = V),
    Ball.Hausdorff ((S.measure p).map (proj V)) (S.relative (intersection p t)) ∧
    ∀ᵐ u ∂(S.measure p).map (proj V), Ball.Hausdorff
      (condDistrib id (proj V) (S.measure p) u)
        (S.relative (S.bottom p) - S.relative (intersection p t))

theorem reduction (S : Similarities A E) (p : Law A) (bd : S.bounded) :
    S.Conclusion p ∨ S.obstruction p := by
  by_cases bad : S.obstruction p
  · exact Or.inr bad
  have least (V : Family p S.Y S.f) (s : ℕ) (hs : s ∈ p.active) :
      IsLeast (S.scores V s) (S.relative V) := by
    rw [S.value bd bad V hs]
    exact S.relative_least bd bad V hs
  left
  refine ⟨S.endpoint_limit,Density.mixture S.measurable (fun s hs =>
    (S.state_dimension bd bad hs).pointwise),?_,?_,?_⟩
  · intro s hs
    rw [←S.all_scores]
    exact least _ _ hs
  · exact fun V s hs => ⟨least V s hs,S.state_quotient bd bad V hs,S.state_fibres bd bad V hs⟩
  intro V t
  have m := (proj V).continuous.measurable
  refine ⟨?_,Density.mixture_fibres S.measurable m (fun s hs =>
    (S.state_ambient bd bad t hs).2)⟩
  rw [measure,Measure.map_map m S.measurable]
  apply Density.mixture (m.comp S.measurable)
  intro s hs
  rw [←Measure.map_map m S.measurable]
  exact (S.state_ambient bd bad t hs).1.pointwise

end Similarities

end CutOverlaps.History.Junction
end

/-! Entropy of a menu whose size may depend on the exact side
information. No bounded-size hypothesis is required. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace Report

variable [Countable I] [Countable J] [IsProbabilityMeasure μ]
    {X : Report Ω I} {Y : Report Ω J}

def menu (p : I → ℝ) (B : I → Finset J) (u : I × J) :=
  if u.2 ∈ B u.1 then p u.1 / (B u.1).card else 0

omit [Countable I] [Countable J] in
theorem menu_sum {p : I → ℝ} (nn : ∀ i, 0 ≤ p i) (m : HasSum p 1)
    {B : I → Finset J} (h : ∀ i, (B i).Nonempty) : HasSum (menu p B) 1 := by
  have each (i : I) : HasSum (fun j => menu p B (i,j)) (p i) := by
    have u := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional J)
      (s := B i) (f := fun j => menu p B (i,j))
      (fun j hj => if_neg hj)
    have q : (∑ j ∈ B i, menu p B (i,j)) = ∑ _j ∈ B i, p i / (B i).card :=
      Finset.sum_congr rfl fun _ e => if_pos e
    rw [q,Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _
      (Nat.cast_pos (α := ℝ) |>.mpr (h i).card_pos).ne'] at u
    exact u
  have pos : 0 ≤ menu p B := by
    intro i
    change 0 ≤ _
    unfold menu
    split
    · exact div_nonneg (nn _) (Nat.cast_nonneg _)
    exact le_rfl
  have total : Summable (menu p B) := (summable_prod_of_nonneg pos).mpr
    ⟨fun i => (each i).summable,by simp only [(each _).tsum_eq]; exact m.summable⟩
  have e : ∑' u, menu p B u = 1 := by
    rw [total.tsum_prod]
    simp only [(each _).tsum_eq,m.tsum_eq]
  exact e ▸ total.hasSum

theorem from_menu (c : FiniteCost μ X)
    {B : I → Finset J} (h : ∀ i, (B i).Nonempty)
    (a : ∀ᵐ x ∂μ, Y x ∈ B (X x)) {g : Ω → ℝ} (i : Integrable g μ)
    (le : ∀ᵐ x ∂μ, Real.log (B (X x)).card / Real.log 2 ≤ g x) :
    FiniteCost μ (X.pair Y) ∧ H μ (X.pair Y) ≤ H μ X + ∫ x, g x ∂μ := by
  let r := fun x => Real.log (B (X x)).card / Real.log 2
  have mr : Measurable r := X.measurable (fun j => Real.log (B j).card / Real.log 2)
  have ir : Integrable r μ := i.mono_nonneg mr.aestronglyMeasurable (ae_of_all _ fun x =>
    div_nonneg (Real.log_natCast_nonneg _) log_two_pos.le) le
  have sr := menu_sum (nn μ X) (total μ X) h
  have u : ∀ t, 0 ≤ menu (mass μ X) B t := by
    intro t
    unfold menu
    split
    · exact div_nonneg (nn _ _ _) (Nat.cast_nonneg _)
    exact le_rfl
  have ip : Integrable (fun x => info μ X x + r x) μ := Integrable.add c ir
  have q : ∀ᵐ x ∂μ, 0 < menu (mass μ X) B (X.pair Y x) ∧
      bits (menu (mass μ X) B (X.pair Y x)) = info μ X x + r x := by
    filter_upwards [a,live μ X] with x hx px
    have pos := Nat.cast_pos (α := ℝ) |>.mpr (h (X x)).card_pos
    simp only [menu,pair,if_pos hx]
    refine ⟨div_pos px pos,?_⟩
    unfold info bits r
    rw [Real.log_div px.ne' pos.ne']
    ring
  obtain ⟨it,cl⟩ := predict (X := X.pair Y) u sr ip q
  rw [integral_add c ir] at cl
  exact ⟨it,cl.trans (add_le_add le_rfl (integral_mono_ae ir i le))⟩

end Report

end CutOverlaps.History.Junction
end

/-! Cubes of side exp(-t) in fixed orthonormal coordinates, at
arbitrary real scales. The estimates below allow dimension zero. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Axis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Fin (finrank ℝ E)
abbrev Index (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Axis E → ℤ

def frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Axis E → ℝ) :=
  (stdOrthonormalBasis ℝ E).toBasis.equivFun.toContinuousLinearEquiv

def width (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  1 + ‖(frame E).toContinuousLinearMap‖ + ‖(frame E).symm.toContinuousLinearMap‖

def key (t : ℝ) (x : E) : Index E := fun i => ⌊Real.exp t * frame E x i⌋

def center (t : ℝ) (k : Index E) : E := (frame E).symm (fun i => k i / Real.exp t)

theorem width_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : 0 < width E := by unfold width; positivity

theorem close (t : ℝ) (x : E) :
    dist x (center t (key t x)) ≤ width E * Real.exp (-t) := by
  have h : ‖frame E x - frame E (center t (key t x))‖ ≤ Real.exp (-t) := by
    rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le,center,
      ContinuousLinearEquiv.apply_symm_apply]
    intro i
    have p := Real.exp_pos t
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le,Real.exp_neg]
    constructor
    · have le := (div_le_iff₀ p).mpr
        (show (key t x i:ℝ) ≤ frame E x i * Real.exp t by rw [mul_comm]; exact Int.floor_le _)
      exact (neg_nonpos.mpr (inv_nonneg.mpr p.le)).trans (sub_nonneg.mpr le)
    rw [sub_le_iff_le_add,inv_eq_one_div,←add_div,le_div_iff₀ p,mul_comm]
    exact (Int.lt_floor_add_one _).le.trans_eq (add_comm _ _)
  rw [dist_eq_norm]
  calc
    _ = ‖(frame E).symm.toContinuousLinearMap
        (frame E x - frame E (center t (key t x)))‖ := by
      simp only [ContinuousLinearEquiv.coe_coe,map_sub,ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ _ := ((frame E).symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) h (norm_nonneg _) (width_pos E).le)

variable [MeasurableSpace E] [BorelSpace E]

theorem key_m (t : ℝ) : Measurable (key (E := E) t) :=
  measurable_pi_lambda _ fun i =>
    (measurable_const.mul ((measurable_pi_apply i).comp (frame E).continuous.measurable)).floor

def cell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ) : Report E (Index E) :=
  Report.point (key_m t)

def H (μ : Measure E) (t : ℝ) := Report.H μ (cell E t) * Real.log 2

end Mesh

end CutOverlaps.History.Junction
end

/-! A finite family of possible labels around each predicted grid
point. Its logarithmic cost is affine in the excess precision. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def box (k : Index E) (w : ℕ) : Finset (Index E) :=
  Fintype.piFinset fun i => Finset.Icc (k i - w) (k i + w)

def side (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R g : ℝ) := ⌈width E * R * Real.exp g⌉₊ + 1

def overhead (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : ℝ) := (finrank ℝ E:ℝ) * Real.log (2 * width E * R + 5)

omit [FiniteDimensional ℝ E] in
theorem box_mem {k j : Index E} {w : ℕ} : j ∈ box k w ↔
    ∀ i, k i - w ≤ j i ∧ j i ≤ k i + w := by
  simp [box]

omit [FiniteDimensional ℝ E] in
theorem symmetric {k j : Index E} {w : ℕ} : j ∈ box k w ↔ k ∈ box j w := by
  simp only [box_mem]
  apply forall_congr'
  intro i
  omega

omit [FiniteDimensional ℝ E] in
theorem box_live (k : Index E) (w : ℕ) : (box k w).Nonempty :=
  ⟨k,box_mem.mpr fun _ => by omega⟩

omit [FiniteDimensional ℝ E] in
theorem box_size (k : Index E) (w : ℕ) : (box k w).card = (2*w+1)^(finrank ℝ E) := by
  rw [box,Fintype.card_piFinset]
  have e (i : Axis E) : (Finset.Icc (k i - w) (k i + w)).card = 2*w+1 := by
    rw [Int.card_Icc]
    omega
  simp only [e,Finset.prod_const,Finset.card_univ,Axis,Fintype.card_fin]

theorem box_price (k : Index E) {R g : ℝ} (pr : 0 ≤ R) (pg : 0 ≤ g) :
    Real.log (box k (side E R g)).card ≤ overhead E R + finrank ℝ E * g := by
  have pw := width_pos E
  have a := Nat.ceil_lt_add_one
    (show 0 ≤ width E * R * Real.exp g by positivity)
  have e : (2 * (side E R g:ℝ) + 1) ≤ (2 * width E * R + 5) * Real.exp g := by
    rw [side,Nat.cast_add,Nat.cast_one]
    linarith only [a,Real.one_le_exp_iff.mpr pg]
  have p : 0 < 2 * (side E R g:ℝ) + 1 := by positivity
  have l := Real.log_le_log p e
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at l
  rw [box_size,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Real.log_pow,overhead,←mul_add]
  exact mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)

theorem reaches {x y : E} {R g t : ℝ} (e : dist x y ≤ R * Real.exp g * Real.exp (-t)) :
    key t x ∈ box (key t y) (side E R g) := by
  apply box_mem.mpr
  intro i
  have h : |frame E x i - frame E y i| ≤ width E * dist x y := by
    rw [←Real.norm_eq_abs,←Pi.sub_apply,←map_sub,dist_eq_norm]
    apply (norm_le_pi_norm _ _).trans
    exact ((frame E).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by
        unfold width
        linarith [norm_nonneg (frame E).symm.toContinuousLinearMap]) (norm_nonneg _))
  have le : |Real.exp t * frame E x i - Real.exp t * frame E y i| ≤
      (⌈width E * R * Real.exp g⌉₊:ℝ) := by
    rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos t)]
    apply le_trans (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left e (width_pos E).le)) (Real.exp_pos _).le)
    apply le_trans _ (Nat.le_ceil _)
    rw [Real.exp_neg]
    exact le_of_eq (by field_simp)
  obtain ⟨a,b⟩ := abs_le.mp le
  unfold key side
  have p := Int.floor_le (Real.exp t * frame E x i)
  have q := Int.lt_floor_add_one (Real.exp t * frame E x i)
  have r := Int.floor_le (Real.exp t * frame E y i)
  have s := Int.lt_floor_add_one (Real.exp t * frame E y i)
  constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith

end Mesh

end CutOverlaps.History.Junction
end

/-! A grid label can be added to any report at a cost controlled
by the logarithmic error in a position predicted from that report. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Report Ω I} [Countable I] {F : Ω → E}

def read {F : Ω → E} (m : Measurable F) (t : ℝ) := (cell E t).pull m

theorem error_price (m : Measurable F) {t R : ℝ} (pr : 0 ≤ R)
    (x : Report.FiniteCost μ X) (P : I → E) (G : I → ℝ)
    (ng : ∀ i, 0 ≤ G i) (ig : Integrable (fun x => G (X x)) μ)
    (good : ∀ᵐ y ∂μ, dist (F y) (P (X y)) ≤ R * Real.exp (G (X y)) * Real.exp (-t)) :
    Report.FiniteCost μ (X.pair (read m t)) ∧
      Report.H μ (X.pair (read m t)) * Real.log 2 ≤ Report.H μ X * Real.log 2 +
        (overhead E R + finrank ℝ E * ∫ y, G (X y) ∂μ) := by
  let B := fun i => box (key t (P i)) (side E R (G i))
  let g := fun y => (overhead E R + finrank ℝ E * G (X y)) / Real.log 2
  have a : ∀ᵐ y ∂μ, read m t y ∈ B (X y) := good.mono fun _ e => reaches e
  have mi : Integrable g μ := ((integrable_const _).add (ig.const_mul _)).div_const _
  have l : ∀ᵐ y ∂μ, Real.log (B (X y)).card / Real.log 2 ≤ g y :=
    ae_of_all _ fun _ => div_le_div_of_nonneg_right (box_price _ pr (ng _)) log_two_pos.le
  obtain ⟨c,h⟩ := Report.from_menu x (B := B) (fun _ => box_live _ _) a mi l
  refine ⟨c, (mul_le_mul_of_nonneg_right h log_two_pos.le).trans ?_⟩
  unfold g
  rw [add_mul,integral_div,div_mul_cancel₀ _ log_two_pos.ne',integral_add
    (integrable_const _) (ig.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]

theorem predicted (m : Measurable F) {t R : ℝ} (pr : 0 ≤ R)
    (x : Report.FiniteCost μ X) (P : I → E) (G : I → ℝ)
    (ng : ∀ i, 0 ≤ G i) (ig : Integrable (fun x => G (X x)) μ)
    (good : ∀ᵐ y ∂μ, dist (F y) (P (X y)) ≤ R * Real.exp (G (X y)) * Real.exp (-t)) :
    Report.FiniteCost μ (read m t) ∧
      Report.H μ (read m t) * Real.log 2 ≤ Report.H μ X * Real.log 2 +
        (overhead E R + finrank ℝ E * ∫ y, G (X y) ∂μ) := by
  have e := error_price m pr x P G ng ig good
  have a := Report.finer (Y := read m t) e.1 (ae_of_all _ fun _ =>
    ae_of_all _ fun _ h => congrArg Prod.snd h)
  exact ⟨a.1,(mul_le_mul_of_nonneg_right a.2 log_two_pos.le).trans e.2⟩

theorem grid_bound {ν : Measure E} [IsProbabilityMeasure ν] {R : ℝ} (pr : 0 ≤ R)
    (h : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (t : ℝ) : Report.FiniteCost ν (cell E t) ∧
    H ν t ≤ overhead E R + finrank ℝ E * max t 0 := by
  let T : Report E Unit := Report.point (measurable_const (a := ()))
  have e : Report.info ν T = fun _ => 0 := by
    funext x
    simp [Report.info,T,Report.point,Report.mass,Report.fibre,bits]
  have c : Report.FiniteCost ν T := by rw [Report.FiniteCost,e]; exact integrable_const _
  have good : ∀ᵐ x ∂ν, dist x 0 ≤ R * Real.exp (max t 0) * Real.exp (-t) := by
    filter_upwards [h] with x hx
    rw [dist_zero_right,mul_assoc,←Real.exp_add]
    exact hx.trans (le_mul_of_one_le_right pr (Real.one_le_exp_iff.mpr
      (by linarith [le_max_left t (0:ℝ)])))
  have p := predicted (F := id) measurable_id pr c (fun _ => 0) (fun _ => max t 0)
    (fun _ => le_max_right _ _) (integrable_const _) good
  have a : Report.H ν T = 0 := by simp [Report.H,e]
  rw [a,zero_mul,zero_add,integral_const,probReal_univ,one_smul] at p
  exact p

end Mesh

end CutOverlaps.History.Junction
end

/-! The score obtained by summing the masses of neighboring cells
has bounded total cost, independently of the scale and of the law. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

def offsets (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  box (0 : Index E) (side E 1 0)

def near (μ : Measure E) (t : ℝ) (k : Index E) :=
  ∑ j ∈ offsets E, mass μ (cell E t) (k+j)

omit [IsProbabilityMeasure μ] in
theorem near_nn (μ : Measure E) (t : ℝ) (k : Index E) : 0 ≤ near μ t k :=
  Finset.sum_nonneg fun _ _ => Report.nn _ _ _

theorem near_sum (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) :
    HasSum (near μ t) (↑(offsets E).card : ℝ) := by
  have a (j : Index E) : HasSum (fun k => mass μ (cell E t) (k+j)) 1 :=
    ((Equiv.addRight j).hasSum_iff (f := mass μ (cell E t))).mpr (Report.total μ (cell E t))
  have b := hasSum_sum (s := offsets E) (a := fun _ => (1:ℝ))
    (f := fun j k => mass μ (cell E t) (k+j)) (fun j _ => a j)
  rwa [Finset.sum_const,nsmul_eq_mul,mul_one] at b

theorem covers (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) (x : E) :
    μ.real (ball x (Real.exp (-t))) ≤ near μ t (key t x) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (measureReal_biUnion_finset_le (offsets E) (fun j => (cell E t).fibre (key t x + j)))
  intro y hy
  have e := reaches (R := 1) (g := 0) (t := t) (x := y) (y := x)
    (by simpa using (mem_ball.mp hy).le)
  refine mem_iUnion₂.mpr ⟨key t y - key t x,?_,?_⟩
  · apply box_mem.mpr
    intro i
    obtain ⟨a,b⟩ := box_mem.mp e i
    simp only [Pi.sub_apply,Pi.zero_apply]
    omega
  change key t y = _
  abel

def penalty (μ : Measure E) (t : ℝ) := Report.ratio μ (cell E t) (near μ t)

theorem expected (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (penalty μ t) μ ∧ (∫ x, penalty μ t x ∂μ) ≤ (offsets E).card :=
  Report.ratio_estimate μ _ (near_nn μ t) (near_sum μ t).summable _
    (near_sum μ t).tsum_eq.le

omit [IsProbabilityMeasure μ] in
theorem penalty_nn (μ : Measure E) (t : ℝ) (x : E) : 0 ≤ penalty μ t x :=
  div_nonneg (near_nn μ t _) (nn _ _ _)

end Mesh

end CutOverlaps.History.Junction
end

/-! At any fixed scale the grid information lies between two
ball informations up to a penalty of uniformly bounded mean. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

def cost (μ : Measure E) (t : ℝ) (x : E) := info μ (cell E t) x * Real.log 2

def radiusCost (μ : Measure E) (a t : ℝ) (x : E) :=
  -Real.log (μ.real (ball x (a * Real.exp (-t))))

omit [IsProbabilityMeasure μ] in
theorem radius_m (μ : Measure E) [IsFiniteMeasure μ] (a t : ℝ) : Measurable (radiusCost μ a t) :=
  (Ball.measurable_mass μ _).log.neg

omit [IsProbabilityMeasure μ] in
theorem cost_m (μ : Measure E) (t : ℝ) : Measurable (cost μ t) :=
  (info_m μ (cell E t)).mul_const _

theorem cost_nn (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) (x : E) :
    0 ≤ cost μ t x := mul_nonneg (bits_nn μ (cell E t) _) log_two_pos.le

omit [IsProbabilityMeasure μ] in
theorem mean_cost (μ : Measure E) (t : ℝ) : (∫ x, cost μ t x ∂μ) = H μ t := by
  rw [H,Report.H,←integral_mul_const]
  rfl

omit [IsProbabilityMeasure μ] in
theorem span (x : E) (t : ℝ) :
    (cell E t).fibre (cell E t x) ⊆ ball x ((3 * width E) * Real.exp (-t)) := by
  intro y hy
  have v := close t y
  rw [show key t y = key t x from hy] at v
  have p := mul_pos (width_pos E) (Real.exp_pos (-t))
  apply mem_ball.mpr
  apply (dist_triangle_right _ _ (center t (key t x))).trans_lt
  linarith only [v,p,close t x]

theorem sandwich (s : x ∈ μ.support) (h : 0 < mass μ (cell E t) (cell E t x)) :
    radiusCost μ (3 * width E) t x ≤ cost μ t x ∧
    cost μ t x ≤ radiusCost μ 1 t x + penalty μ t x := by
  have e : cost μ t x = -Real.log (mass μ (cell E t) (cell E t x)) :=
    div_mul_cancel₀ _ log_two_pos.ne'
  constructor
  · rw [radiusCost,e]
    exact neg_le_neg (Real.log_le_log h (measureReal_mono (span x t)))
  have pos := Density.support_open s _ (Real.exp_pos (-t))
  have lo := covers μ t x
  have q := Report.compare h (pos.trans_le lo)
  rw [bits,bits,←add_div,div_le_div_iff_of_pos_right log_two_pos] at q
  rw [e,radiusCost,one_mul]
  have a := Real.log_le_log pos lo
  change _ ≤ _ + near μ t (key t x) / mass μ (cell E t) (cell E t x)
  linarith only [q,a]

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem radius_limit (h : Density.Exponent (fun r => μ.real (ball x r)) D) (pa : 0 < a) :
    Tendsto (fun t => radiusCost μ a t x / t) atTop (𝓝 D) := by
  have t : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun _ => Real.exp_pos _⟩
  have l := (show Tendsto _ _ _ from Density.change_scale h pa).comp t
  apply l.congr'
  filter_upwards with t
  rw [Function.comp_apply,Real.log_exp,radiusCost,div_neg_eq_neg_div,neg_div]

end Mesh

end CutOverlaps.History.Junction
end

/-! A selected event costs at most its probability times the
logarithmic size of the available grid, plus one natural unit. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

def Bounded (μ : Measure E) (R : ℝ) := 0 ≤ R ∧ ∀ᵐ x ∂μ, ‖x‖ ≤ R

theorem Bounded.finite (bd : Bounded μ R) (t : ℝ) :
    Integrable (cost μ t) μ :=
  (show Integrable (info μ (cell E t)) μ from
    (grid_bound bd.1 bd.2 t).1).mul_const (Real.log 2)

theorem selected (bd : Bounded μ R) {s : Set E} (m : MeasurableSet s)
    (pt : 0 < t) :
    (∫ x in s, cost μ t x ∂μ) ≤ μ.real s * (overhead E R + finrank ℝ E * t) + 1 := by
  by_cases z : μ s = 0
  · simp [Measure.restrict_eq_zero.mpr z,Measure.real_def,z]
  let ν := ProbabilityTheory.cond μ s
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure z
  have b : ∀ᵐ x ∂ν, ‖x‖ ≤ R :=
    by
      unfold ν ProbabilityTheory.cond
      rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))]
      exact ae_restrict_of_ae bd.2
  have h := (grid_bound bd.1 b t).2
  rw [max_eq_left pt.le] at h
  have pos : 0 < μ.real s := ENNReal.toReal_pos z (measure_ne_top _ _)
  have l : μ.real s * bits (μ.real s) * Real.log 2 ≤ 1 := by
    rw [mul_assoc,bits,div_mul_cancel₀ _ log_two_pos.ne']
    have r := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv] at r
    apply (mul_le_mul_of_nonneg_left r pos.le).trans
    rw [mul_sub,mul_inv_cancel₀ pos.ne',mul_one]
    exact sub_le_self _ pos.le
  have a := Report.adjust m z (grid_bound bd.1 bd.2 t).1
  unfold cost
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right a log_two_pos.le).trans ?_
  rw [mul_add,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h pos.le) l

theorem selected_limit (bd : Bounded μ R) {s : ℝ → Set E}
    (m : ∀ t, MeasurableSet (s t))
    (small : Tendsto (fun t => μ.real (s t)) atTop (𝓝 0)) :
    Tendsto (fun t => (∫ x in s t, cost μ t x ∂μ) / t) atTop (𝓝 0) := by
  have a := ((tendsto_const_nhds (x := overhead E R)).div_atTop
    (tendsto_id (x := atTop))).add_const (finrank ℝ E:ℝ)
  have l := (small.mul a).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_id (x := atTop)))
  rw [zero_mul,add_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (integral_nonneg (cost_nn μ t)) ht.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  apply (div_le_div_of_nonneg_right (selected bd (m t) ht) ht.le).trans
  rw [add_div,mul_div_assoc,add_div,mul_div_cancel_right₀ _ ht.ne']
  exact le_rfl

end Mesh

end CutOverlaps.History.Junction
end
