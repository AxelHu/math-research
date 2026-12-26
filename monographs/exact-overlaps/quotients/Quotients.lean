import CutOverlaps.IidSpelling
import CutOverlaps.PairResidualLeast
import CutOverlaps.RotationCone
import CutOverlaps.RotationFormula
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Optimal quotient directions for stationary similarities

A supplement to Theorem 1.3.1 of *Exact overlaps and dimension for
stationary measures and conformal attractors*.

* `directions` takes the original similarities and the source as inputs.
  See `Conclusions` for the full statement.
* `sparse_scan` and `menu_size` give a finite optimization at each length.
* `all_sources` and `sparse_optimal` give a countable list and sparse certificates.
* `trapping` and `locking` hold uniformly in the positive block length.
* `Dyadic.classification`, `Dyadic.infinitely_many` and `Dyadic.actual`
  give the rational/irrational dichotomy for the same source and system.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orient
open Orbit CompactTurn

/-! ## Output quotients and the compact rotation group -/

section DirectionSection

variable {K : Type*} [Fintype K] {A : Type*}
  {s : A → RatioMark K} {V W : Plane K}

def shiftPlane (U : Turn K) (V : Plane K) : Plane K :=
  V.map U.toLinearEquiv.toLinearMap

theorem shift_mem (U : Turn K) (x : Space K) :
    x ∈ shiftPlane U V ↔ U⁻¹ x ∈ V := by
  unfold shiftPlane
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl

theorem shift_mul (U g : Turn K) (V : Plane K) :
    shiftPlane (U * g) V = shiftPlane U (shiftPlane g V) := by
  ext x
  rw [shift_mem,shift_mem,shift_mem,mul_inv_rev]
  rfl

theorem shift_inf (U : Turn K) (V W : Plane K) :
    shiftPlane U (V ⊓ W) = shiftPlane U V ⊓ shiftPlane U W :=
  Submodule.map_inf _ U.injective

theorem shift_sup (U : Turn K) (V W : Plane K) :
    shiftPlane U (V ⊔ W) = shiftPlane U V ⊔ shiftPlane U W :=
  Submodule.map_sup _ _ _

theorem shift_rank (U : Turn K) (V : Plane K) :
    finrank ℝ (shiftPlane U V) = finrank ℝ V :=
  (V.equivMapOfInjective U.toLinearEquiv.toLinearMap U.injective).finrank_eq.symm

theorem closed_membership (x : Space K) (V : Plane K) :
    IsClosed {U : Turn K | U x ∈ V} := by
  have h : Continuous (fun U : Turn K => U x) :=
    (matrix_isometry (K := K)).continuous.clm_apply (continuous_const (y := x))
  exact V.closed_of_finiteDimensional.preimage h

theorem hull_apply (v : invariant s V) {U : Turn K} (hu : U ∈ hull s) :
    ∀ x ∈ V, U x ∈ V := by
  intro x hx
  exact closure_minimal (s := (Nearby.generated s : Set (Turn K)))
    (fun _ hg => Nearby.closed_plane v hg x hx) (closed_membership x V) hu

theorem shift_eq (v : invariant s V) {U : Turn K} (hu : U ∈ hull s) :
    shiftPlane U V = V := by
  ext x
  rw [shift_mem]
  constructor
  · intro hx
    simpa using hull_apply v hu _ hx
  exact hull_apply v ((hull s).inv_mem hu) x

theorem invariant_of_le (lower : ∀ U ∈ hull s, V ≤ shiftPlane U V) :
    invariant s V := by
  intro a x hx
  have h := lower _ ((hull s).inv_mem
    ((Nearby.generated s).le_topologicalClosure (Nearby.letters s a))) hx
  rw [shift_mem,inv_inv] at h
  exact h

end DirectionSection

section ShadowSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

/-- Observe every word as a map on the entire input space, taking only the
output modulo V. This does not require V to be invariant. -/
def shadow (n : ℕ) (V : Plane K) : Cells (Path A) :=
  let f := Affine.letter (RatioMark.linear s) c
  let g := fun w : Word A n => fun z => V.mkQ (multiply f n (extend w) z)
  byLabel (fun x => g (block 0 n x)) (fun b => prefix_measurable (fun w => g w = b))
    ((finite_range g).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

theorem shadow_eq (n : ℕ) (x y : Path A) :
    y ∈ (shadow s c n V).atPoint x ↔
      ∀ z, multiply (Affine.letter (RatioMark.linear s) c) n y z -
        multiply (Affine.letter (RatioMark.linear s) c) n x z ∈ V := by
  let f := Affine.letter (RatioMark.linear s) c
  have e : ∀ z : Path A, multiply f n (extend (block 0 n z)) = multiply f n z :=
    fun z => multiply_depends f n (read_extend (block 0 n z))
  change (fun z => V.mkQ (multiply f n (extend (block 0 n y)) z)) =
    (fun z => V.mkQ (multiply f n (extend (block 0 n x)) z)) ↔ _
  rw [e,e,funext_iff]
  exact forall_congr' fun z => by rw [←sub_eq_zero,←map_sub,←LinearMap.mem_ker,Submodule.ker_mkQ]

def bill (n : ℕ) (V : Plane K) := entropyOf p (shadow s c n V)

theorem bill_invariant (v : invariant s V) (n : ℕ) :
    bill p s c n V = entropyOf p (productLabel (induced s c V) n) := by
  have h (x y : Path A) : y ∈ (shadow s c n V).atPoint x ↔
      y ∈ (productLabel (induced s c V) n).atPoint x := by
    rw [shadow_eq,quotient_cells_iff v]
  exact le_antisymm (entropy_refinement p fun x y => (h x y).mpr)
    (entropy_refinement p fun x y => (h x y).mp)

theorem bill_submodular (n : ℕ) (V W : Plane K) :
    bill p s c n (V ⊓ W) + bill p s c n (V ⊔ W) ≤
      bill p s c n V + bill p s c n W := by
  refine submodular_entropy p ?_ ?_ ?_
  · intro x y h
    rw [shadow_eq]
    exact fun z => ⟨(shadow_eq s c n x y).mp h.1 z,(shadow_eq s c n x y).mp h.2 z⟩
  · intro x y h
    rw [shadow_eq] at h ⊢
    exact fun z => (show V ≤ V ⊔ W from le_sup_left) (h z)
  · intro x y h
    rw [shadow_eq] at h ⊢
    exact fun z => (show W ≤ V ⊔ W from le_sup_right) (h z)

end ShadowSection

section SymmetrySection

variable {K : Type*} [Fintype K] {A : Type*}
  {s : A → RatioMark K} {V W : Plane K}

open Cone

/-- The closure of the rotations generated by the letters, with its Borel structure. -/
abbrev Frame (s : A → RatioMark K) := ↥(hull s)

scoped instance frameMeasurable (s : A → RatioMark K) :
    MeasurableSpace (Frame s) := borel _

scoped instance frameBorel (s : A → RatioMark K) :
    BorelSpace (Frame s) := ⟨rfl⟩

scoped instance frameCompact (s : A → RatioMark K) : CompactSpace (Frame s) :=
  isCompact_iff_compactSpace.mp (Nearby.generated s).isClosed_topologicalClosure.isCompact

def average (s : A → RatioMark K) (F : Plane K → ℝ) (V : Plane K) : ℝ :=
  ∫ U : Frame s, F (shiftPlane U.val V) ∂(haar (Frame s))

theorem average_move (F : Plane K → ℝ) (V : Plane K) (g : Frame s) :
    average s F (shiftPlane g.val V) = average s F V := by
  unfold average
  simp_rw [←shift_mul]
  exact integral_mul_right_eq_self (μ := haar (Frame s))
    (fun U : Frame s => F (shiftPlane U.val V)) g

theorem average_fixed (F : Plane K → ℝ) (v : invariant s V) :
    average s F V = F V := by
  have e : (fun U : Frame s => F (shiftPlane U.val V)) = fun _ => F V :=
    funext fun U => congrArg F (shift_eq v U.property)
  unfold average
  rw [e,integral_const]
  simp

def Ready (s : A → RatioMark K) (F : Plane K → ℝ) :=
  ∀ V, Integrable (fun U : Frame s => F (shiftPlane U.val V)) (haar (Frame s))

theorem average_submodular {F : Plane K → ℝ} (integrable : Ready s F)
    (submod : ∀ V W, F (V ⊓ W) + F (V ⊔ W) ≤ F V + F W)
    (V W : Plane K) :
    average s F (V ⊓ W) + average s F (V ⊔ W) ≤ average s F V + average s F W := by
  unfold average
  rw [←integral_add (integrable _) (integrable _),←integral_add (integrable _) (integrable _)]
  apply integral_mono ((integrable _).add (integrable _)) ((integrable _).add (integrable _))
  intro U
  simp only [Pi.add_apply,shift_inf,shift_sup]
  exact submod _ _

/-- The least minimizer of a rotation-averaged submodular function is fixed.
This does not require any topology on the family of candidate planes. -/
theorem average_select {F : Plane K → ℝ} {T : Plane K} (base : invariant s T)
    (integrable : Ready s F) (nonneg : ∀ V, T ≤ V → 0 ≤ F V)
    (submod : ∀ V W, F (V ⊓ W) + F (V ⊔ W) ≤ F V + F W) :
    ∃ V, T ≤ V ∧ invariant s V ∧ (∀ W, T ≤ W → F V ≤ average s F W) ∧
      ∀ W, T ≤ W → average s F W = F V → V ≤ W := by
  let rank := fun V : Plane K => finrank ℝ V
  have strict : StrictMono rank := fun _ _ h => Submodule.finrank_lt_finrank_of_lt h
  have keep {W : Plane K} (w : T ≤ W) (g : Frame s) : T ≤ shiftPlane g.val W := by
    have h : shiftPlane g.val T ≤ shiftPlane g.val W := Submodule.map_mono w
    rwa [shift_eq base g.property] at h
  have low : BddBelow (average s F '' Ici T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨W,hW,rfl⟩
    exact integral_nonneg (fun g => nonneg _ (keep hW g))
  obtain ⟨V,v,least,below⟩ := least_minimizer rank strict
    ⟨finrank ℝ (Space K),fun X _ => X.finrank_le⟩ nonempty_Ici
    (fun X i Y j => (show T ≤ X ⊓ Y from le_inf (show T ≤ X from i) (show T ≤ Y from j)))
    (fun X i Y _ => (show T ≤ X ⊔ Y from (show T ≤ X from i).trans le_sup_left))
    (average s F) low (fun X _ Y _ => average_submodular integrable submod X Y)
  have fixed : invariant s V := by
    apply invariant_of_le
    intro g hg
    exact below _ (keep v ⟨g,hg⟩) (average_move F V ⟨g,hg⟩)
  refine ⟨V,v,fixed,?_,?_⟩
  · intro W w
    rw [←average_fixed F fixed]
    exact least.2 (mem_image_of_mem _ (show W ∈ Ici T from w))
  intro W w hw
  exact below W w (hw.trans (average_fixed F fixed).symm)

end SymmetrySection

section TableSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone

/-- The finite table retains the equivalence relation on words, not the
values of the quotient maps. -/
def pattern (n : ℕ) (V : Plane K) (U : Frame s) (u v : Word A n) : Prop :=
  extend v ∈ (shadow s c n (shiftPlane U.val V)).atPoint (extend u)

theorem measurable_pattern (n : ℕ) (V : Plane K) :
    Measurable (pattern s c n V) := by
  refine measurable_pi_lambda _ fun u => measurable_pi_lambda _ fun v => ?_
  rw [←measurableSet_setOf]
  simp only [pattern,shadow_eq,shift_mem]
  rw [setOf_forall]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro x
  let f := Affine.letter (RatioMark.linear s) c
  let z := multiply f n (extend v) x - multiply f n (extend u) x
  have h : Continuous (fun U : Frame s => U.val⁻¹) := continuous_subtype_val.inv
  exact (closed_membership z V).preimage h

theorem pattern_iff (n : ℕ) (V : Plane K) (U : Frame s) (x y : Path A) :
    pattern s c n V U (block 0 n x) (block 0 n y) ↔
      y ∈ (shadow s c n (shiftPlane U.val V)).atPoint x := by
  unfold pattern
  rw [shadow_eq,shadow_eq]
  let f := Affine.letter (RatioMark.linear s) c
  have e : ∀ z : Path A, multiply f n (extend (block 0 n z)) = multiply f n z :=
    fun z => multiply_depends f n (read_extend (block 0 n z))
  rw [e,e]

theorem bill_congr (n : ℕ) (V : Plane K) (U g : Frame s)
    (same : pattern s c n V U = pattern s c n V g) :
    bill p s c n (shiftPlane U.val V) = bill p s c n (shiftPlane g.val V) := by
  have h (x y : Path A) : y ∈ (shadow s c n (shiftPlane U.val V)).atPoint x ↔
      y ∈ (shadow s c n (shiftPlane g.val V)).atPoint x := by
    rw [←pattern_iff,←pattern_iff,same]
  exact le_antisymm (entropy_refinement p fun x y => (h x y).mpr)
    (entropy_refinement p fun x y => (h x y).mp)

theorem ready_bill (n : ℕ) : Ready s (bill p s c n) := by
  intro V
  let code := pattern s c n V
  let B := Word A n → Word A n → Prop
  let price (t : B) := if h : ∃ U, code U = t then
      bill p s c n (shiftPlane h.choose.val V) else 0
  have eq : (fun U : Frame s => bill p s c n (shiftPlane U.val V)) = price ∘ code := by
    funext U
    have h : ∃ g, code g = code U := ⟨U,rfl⟩
    change _ = price (code U)
    rw [show price (code U) = _ from dif_pos h]
    exact bill_congr p s c n V U _ h.choose_spec.symm
  rw [eq]
  have hm : Measurable code := measurable_pattern s c n V
  exact (integrable_map_measure (g := price) Integrable.of_finite.aestronglyMeasurable
    hm.aemeasurable).mp Integrable.of_finite

end TableSection

/-! ## Block variational formula and late recovery -/

section BlockSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone
variable {T : Plane K}

/-- Block score before averaging. -/
def trial (T : Plane K) (n : ℕ) (V : Plane K) :=
  (finrank ℝ V : ℝ) - finrank ℝ T + (bill p s c n V / n) / Natural.chi p s

theorem trial_ready (T : Plane K) (n : ℕ) : Ready s (trial p s c T n) := by
  intro X
  simp only [trial,shift_rank]
  exact (integrable_const _).add (((ready_bill p s c n X).div_const _).div_const _)

theorem trial_nonneg (positive : 0 < Natural.chi p s) (n : ℕ)
    (V : Plane K) (v : T ≤ V) : 0 ≤ trial p s c T n V :=
  add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono v)))
    (div_nonneg (div_nonneg (entropy_nonneg p.law MeasurableSet.univ _ _)
      (Nat.cast_nonneg _)) positive.le)

theorem trial_submodular (positive : 0 < Natural.chi p s)
    (T : Plane K) (n : ℕ) (V W : Plane K) :
    trial p s c T n (V ⊓ W) + trial p s c T n (V ⊔ W) ≤
      trial p s c T n V + trial p s c T n W := by
  have e : (finrank ℝ ↥(V ⊔ W) : ℝ) + finrank ℝ ↥(V ⊓ W) =
      (finrank ℝ V : ℝ) + finrank ℝ W := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq V W
  have h := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (bill_submodular p s c n V W)
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)) positive.le
  simp only [add_div] at h
  unfold trial
  linarith only [e,h]

theorem finite_select (positive : 0 < Natural.chi p s) (t : invariant s T) (n : ℕ) :
    ∃ V, T ≤ V ∧ invariant s V ∧
      (∀ W, T ≤ W → trial p s c T n V ≤ average s (trial p s c T n) W) ∧
      ∀ W, T ≤ W → average s (trial p s c T n) W = trial p s c T n V → V ≤ W :=
  average_select t (trial_ready p s c T n) (trial_nonneg p s c positive n)
    (trial_submodular p s c positive T n)

theorem trial_limit (T : Plane K) (v : invariant s V) :
    Tendsto (fun n => trial p s c T n V) atTop (𝓝 (objective s c p T V)) := by
  simp only [trial, bill_invariant p s c v]
  exact tendsto_const_nhds.add ((rate_limit _ p).div_const _)

theorem objective_le (positive : 0 < Natural.chi p s)
    (T : Plane K) (v : invariant s V) {n : ℕ} (pos : n ≠ 0) :
    objective s c p T V ≤ trial p s c T n V := by
  unfold objective trial
  rw [bill_invariant p s c v]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ positive.le
  apply (CutOverlaps.subadditive _ p).lim_le_div _ pos
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  exact div_nonneg (entropy_nonneg p.law MeasurableSet.univ _ _) (Nat.cast_nonneg m)

end BlockSection

section RecoverySection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone
variable {T : Plane K}

def values (T : Plane K) (n : ℕ) := average s (trial p s c T n) '' Ici T

def optimum (T : Plane K) (n : ℕ) := sInf (values p s c T n)

theorem selector (positive : 0 < Natural.chi p s) (t : invariant s T) (n : ℕ) :
    ∃ V, T ≤ V ∧ invariant s V ∧
      trial p s c T n V = optimum p s c T n ∧
      IsLeast (values p s c T n) (optimum p s c T n) ∧
      ∀ W, T ≤ W → average s (trial p s c T n) W = optimum p s c T n → V ≤ W := by
  obtain ⟨V,v,f,h,b⟩ := finite_select p s c positive t n
  have least : IsLeast (values p s c T n) (trial p s c T n V) := by
    refine ⟨⟨V,v,average_fixed _ f⟩,?_⟩
    rintro _ ⟨W,w,rfl⟩
    exact h W w
  have eq : optimum p s c T n = trial p s c T n V := least.csInf_eq
  rw [eq]
  exact ⟨V,v,f,rfl,least,b⟩

variable {p s c}

theorem lower (positive : 0 < Natural.chi p s) (t : invariant s T)
    {D : ℝ} (bound : D ∈ lowerBounds (scores s c p T))
    {n : ℕ} (pos : n ≠ 0) : D ≤ optimum p s c T n := by
  obtain ⟨V,v,f,e,_⟩ := selector p s c positive t n
  exact (bound (show objective s c p T V ∈ scores s c p T from ⟨V,v,f,rfl⟩)).trans
    ((objective_le p s c positive T f pos).trans_eq e)

theorem converge (positive : 0 < Natural.chi p s) (t : invariant s T)
    {D : ℝ} (least : IsLeast (scores s c p T) D) :
    Tendsto (optimum p s c T) atTop (𝓝 D) := by
  obtain ⟨V,v,f,e⟩ := least.1
  change objective s c p T V = D at e
  have upper := trial_limit p s c T f
  rw [e] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact lower positive t least.2 hn.ne'
  refine Eventually.of_forall fun n => ?_
  obtain ⟨_,_,_,_,h,_⟩ := selector p s c positive t n
  exact h.2 ⟨V,v,average_fixed _ f⟩

/-- Arbitrarily late blocks suffice. The best averaged output score over
all planes, starting at any positive length, has infimum D. -/
theorem recovery (positive : 0 < Natural.chi p s) (t : invariant s T)
    {D : ℝ} (least : IsLeast (scores s c p T) D) (m : ℕ) :
    IsGLB {z | ∃ n : ℕ, m < n ∧ z ∈ values p s c T n} D := by
  constructor
  · rintro z ⟨n,hn,hz⟩
    obtain ⟨_,_,_,_,h,_⟩ := selector p s c positive t n
    exact (lower positive t least.2 (Nat.zero_lt_of_lt hn).ne').trans (h.2 hz)
  intro B hB
  apply ge_of_tendsto (converge positive t least)
  filter_upwards [eventually_gt_atTop m] with n hn
  obtain ⟨_,_,_,_,h,_⟩ := selector p s c positive t n
  exact hB ⟨n,hn,h.1⟩

end RecoverySection

section DimensionSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone
variable {T : Plane K}

/-- The formula at a fixed invariant base, including every positive block
lower bound and recovery from arbitrarily late blocks. -/
def Recovered (T : Plane K) (D : ℝ) : Prop :=
  (∀ n : ℕ, n ≠ 0 → ∀ V, T ≤ V → D ≤ average s (trial p s c T n) V) ∧
  Tendsto (optimum p s c T) atTop (𝓝 D) ∧
  ∀ m : ℕ, IsGLB {z | ∃ n : ℕ, m < n ∧ z ∈ values p s c T n} D

theorem from_least (positive : 0 < Natural.chi p s) (t : invariant s T)
    {D : ℝ} (least : IsLeast (scores s c p T) D) :
    Recovered p s c T D := by
  refine ⟨?_,converge positive t least,recovery positive t least⟩
  intro n hn V v
  obtain ⟨_,_,_,_,h,_⟩ := selector p s c positive t n
  exact (lower positive t least.2 hn).trans (h.2 ⟨V,v,rfl⟩)

end DimensionSection

/-! ## Recovery of optimal kernels by one length -/

section CollisionsSection

variable {K A : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)
    {V T : Plane K} {n : ℕ}

abbrev atWord (n : ℕ) (w : Path A) : Function.End (Space K) :=
  multiply (Affine.letter (RatioMark.linear s) c) n w

def diff (n : ℕ) (x y : Path A) (z : Space K) : Space K :=
  atWord s c n x z - atWord s c n y z

/-- All displacements of two words which agree after projecting their outputs. -/
def collisions (n : ℕ) (V : Plane K) : Set (Space K) :=
  {d | ∃ x y : Path A, (∀ z, diff s c n x y z ∈ V) ∧ ∃ z, diff s c n x y z = d}

theorem onto (a : A) : Function.Surjective (Affine.letter (RatioMark.linear s) c a) := by
  intro z
  obtain ⟨x,h⟩ := (s a).unitaryPart.surjective ((s a).ratio⁻¹ • (z - c a))
  refine ⟨x,?_⟩
  change c a + (s a).act x = _
  rw [RatioMark.act_unitary,h,smul_inv_smul₀ (s a).pos.ne',add_sub_cancel]

theorem append_one (n : ℕ) (x : Path A) (a : A) :
    ∃ y : Path A, ∀ z, atWord s c (n+1) y z =
      atWord s c n x (Affine.letter (RatioMark.linear s) c a z) := by
  let y := Function.update x (n : ℤ) a
  have e : block 0 n y = block 0 n x := by
    funext i
    simp only [MobiusOverlaps.Cuts.block,Nat.cast_zero,zero_add,y,Function.update_of_ne
      (show (i.val:ℤ) ≠ (n:ℤ) by omega)]
  refine ⟨y,fun z => ?_⟩
  change atWord s c n y (Affine.letter (RatioMark.linear s) c (y n) z) = _
  rw [show y n = a from Function.update_self _ _ _,
    show atWord s c n y = atWord s c n x from multiply_depends _ n e]

theorem collisions_step (n : ℕ) (V : Plane K) :
    collisions s c n V ⊆ collisions s c (n+1) V := by
  rintro d ⟨x,y,h,z,rfl⟩
  let a := x 0
  obtain ⟨u,hu⟩ := append_one s c n x a
  obtain ⟨v,hv⟩ := append_one s c n y a
  obtain ⟨b,hb⟩ := onto s c a z
  refine ⟨u,v,fun w => ?_,b,?_⟩
  · rw [diff,hu,hv]
    exact h _
  rw [diff,hu,hv,hb]
  rfl

theorem start_one (n : ℕ) (x : Path A) (a : A) :
    ∃ y : Path A, ∀ z, atWord s c (n+1) y z = c a + (s a).act (atWord s c n x z) := by
  let y : Path A := fun j => if j = 0 then a else x (j-1)
  have e : block 0 n (shift 1 y) = block 0 n x := by
    funext i
    simp [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,y,show (i.val:ℤ) + 1 ≠ 0 by omega]
  refine ⟨y,fun z => ?_⟩
  have p := multiply_add (Affine.letter (RatioMark.linear s) c) 1 n y
  rw [Nat.add_comm 1, Nat.cast_one,multiply_depends (Affine.letter (RatioMark.linear s) c) n e] at p
  rw [atWord,p]
  change c (y 0) + (s (y 0)).act (atWord s c n x z) = _
  rw [show y 0 = a by simp [y]]

theorem collisions_turn (v : invariant s V) {z : Space K} (h : z ∈ collisions s c n V)
    (a : A) : (s a).ratio • (s a).unitaryPart z ∈ collisions s c (n+1) V := by
  obtain ⟨x,y,p,t,rfl⟩ := h
  obtain ⟨u,hu⟩ := start_one s c n x a
  obtain ⟨w,hw⟩ := start_one s c n y a
  have e (b : Space K) : diff s c (n+1) u w b =
      (s a).ratio • (s a).unitaryPart (diff s c n x y b) := by
    rw [diff,hu,hw,add_sub_add_left_eq_sub,←map_sub,RatioMark.act_unitary]
    rfl
  exact ⟨u,w,fun b => (e b).symm ▸ V.smul_mem _ (v a _ (p b)),t,e t⟩

end CollisionsSection

section ReconstructionSection

variable {K A : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)
    {V T : Plane K} {n : ℕ}

/-- No rotations of witnesses have been added to this span. -/
def recover (T : Plane K) (n : ℕ) (V : Plane K) : Plane K :=
  T ⊔ Submodule.span ℝ (collisions s c n V)

theorem recover_le (h : T ≤ V) (n : ℕ) : recover s c T n V ≤ V := by
  apply sup_le h
  rw [Submodule.span_le]
  rintro _ ⟨x,y,p,z,rfl⟩
  exact p z

theorem collision_mem (T : Plane K) {z : Space K} (h : z ∈ collisions s c n V) :
    z ∈ recover s c T n V :=
  (show Submodule.span ℝ (collisions s c n V) ≤ recover s c T n V from le_sup_right)
    (Submodule.subset_span h)

theorem increasing (T V : Plane K) : Monotone (fun n => recover s c T n V) :=
  monotone_nat_of_le_succ fun n =>
    sup_le_sup_left (Submodule.span_mono (collisions_step s c n V)) T

theorem maximum_rank (f : ℕ → Plane K) (mono : Monotone f) :
    ∃ n, ∀ m, f m ≤ f n := by
  let d := fun i => finrank ℝ (f i)
  have bd : BddAbove (range d) := by
    refine ⟨finrank ℝ (Space K),?_⟩
    rintro _ ⟨m,rfl⟩
    exact (f m).finrank_le
  obtain ⟨n,hn⟩ := Nat.sSup_mem (range_nonempty d) bd
  refine ⟨n,fun m => ?_⟩
  rcases le_total m n with h|h
  · exact mono h
  have le : d m ≤ d n := (le_csSup bd (mem_range_self m)).trans_eq hn.symm
  exact (Submodule.eq_of_le_of_finrank_le (mono h) le).ge

theorem recover_invariant (t : invariant s T) (v : invariant s V)
    (step : recover s c T (n+1) V ≤ recover s c T n V) :
    invariant s (recover s c T n V) := by
  intro a
  let L := (s a).unitaryPart.toLinearEquiv.toLinearMap
  change recover s c T n V ≤ (recover s c T n V).comap L
  refine sup_le (fun x hx => (show T ≤ recover s c T n V from le_sup_left) (t a x hx)) ?_
  rw [Submodule.span_le]
  intro z hz
  have h := step (collision_mem s c T (collisions_turn s c v hz a))
  have h' := (recover s c T n V).smul_mem (s a).ratio⁻¹ h
  rw [inv_smul_smul₀ (s a).pos.ne'] at h'
  exact h'

theorem all_lengths (t : invariant s T) (v : invariant s V) (h : T ≤ V) :
    ∃ N, ∀ n ≥ N, T ≤ recover s c T n V ∧ recover s c T n V ≤ V ∧
      invariant s (recover s c T n V) ∧
      ∀ m, collisions s c m V ⊆ (recover s c T n V : Set (Space K)) := by
  obtain ⟨N,H⟩ := maximum_rank _ (increasing s c T V)
  refine ⟨N,fun n hn => ?_⟩
  have top (m) : recover s c T m V ≤ recover s c T n V :=
    (H m).trans (increasing s c T V hn)
  exact ⟨le_sup_left,recover_le s c h n,recover_invariant s c t v (top _),
    fun m _ hx => top m (collision_mem s c T hx)⟩

end ReconstructionSection

section RigiditySection

variable {K A : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)
    {V T : Plane K} {n : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem retained {U : Plane K} (v : invariant s V) (u : invariant s U)
    (low : U ≤ V) (keep : ∀ m, collisions s c m V ⊆ (U : Set (Space K))) (m : ℕ) :
    productLabel (induced s c V) m = productLabel (induced s c U) m := by
  apply Cells.ext
  intro x
  ext y
  rw [quotient_cells_iff v,quotient_cells_iff u]
  exact ⟨fun h z => keep m ⟨y,x,h,z,rfl⟩,fun h z => low (h z)⟩

theorem same_rate {U : Plane K} (v : invariant s V) (u : invariant s U)
    (low : U ≤ V) (keep : ∀ m, collisions s c m V ⊆ (U : Set (Space K))) :
    rateOf (induced s c V) p = rateOf (induced s c U) p := by
  have h := rate_limit (induced s c V) p
  have e : productLabel (induced s c V) = productLabel (induced s c U) :=
    funext (retained s c v u low keep)
  rw [e] at h
  exact tendsto_nhds_unique h (rate_limit _ p)

/-- Every minimizing plane is the span of the base and the displacements
from a single length. In fact every sufficiently large length works. -/
theorem rigidity (t : invariant s T) (v : invariant s V) (tv : T ≤ V)
    (least : IsLeast (scores s c p T) (objective s c p T V)) :
    ∃ N, ∀ n ≥ N, recover s c T n V = V := by
  obtain ⟨N,h⟩ := all_lengths s c t v tv
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨up,low,u,keep⟩ := h n hn
  have r := same_rate s c p v u low keep
  have b := least.2 (show objective s c p T (recover s c T n V) ∈ scores s c p T from
    ⟨_,up,u,rfl⟩)
  unfold objective at b
  rw [r] at b
  exact Submodule.eq_of_le_of_finrank_le low
    (Nat.cast_le (α := ℝ) |>.mp (by linarith only [b]))

end RigiditySection

section CatalogueSection

variable {K A : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)
    {V T : Plane K} {n : ℕ}

/-- A table is just a set of pairs of words of the same length. -/
abbrev Table (A : Type*) (n : ℕ) := Word A n → Word A n → Prop

variable [Nonempty A]

def pairs (n : ℕ) (V : Plane K) : Table A n :=
  fun x y => ∀ z, diff s c n (extend x) (extend y) z ∈ V

def decode (T : Plane K) (n : ℕ) (P : Table A n) : Plane K :=
  T ⊔ Submodule.span ℝ {d | ∃ x y : Word A n, P x y ∧
    ∃ z, diff s c n (extend x) (extend y) z = d}

theorem reconstruct (T V : Plane K) (n : ℕ) :
    decode s c T n (pairs s c n V) = recover s c T n V := by
  unfold decode recover
  congr 2
  ext z
  constructor
  · rintro ⟨x,y,h,b,rfl⟩
    exact ⟨extend x,extend y,h,b,rfl⟩
  rintro ⟨x,y,h,b,rfl⟩
  have e (w : Path A) : atWord s c n (extend (block 0 n w)) = atWord s c n w :=
    multiply_depends _ n (read_extend (block 0 n w))
  refine ⟨block 0 n x,block 0 n y,fun d => ?_,b,?_⟩
  · rw [diff,e,e]
    exact h d
  rw [diff,e,e]
  rfl

/-- This catalogue is independent of the source, the entropy and the
contraction exponent in the variational objective. -/
def catalogue (T : Plane K) : Set (Plane K) :=
  ⋃ n, range (decode s c T n)

theorem countable [Finite A] (T : Plane K) : (catalogue s c T).Countable :=
  countable_iUnion fun n => (finite_range (decode s c T n)).countable

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem listed (p : Process A) (t : invariant s T) (v : invariant s V) (tv : T ≤ V)
    (least : IsLeast (scores s c p T) (objective s c p T V)) :
    V ∈ catalogue s c T := by
  obtain ⟨N,h⟩ := rigidity s c p t v tv least
  exact mem_iUnion.mpr ⟨N,pairs s c N V,(reconstruct s c T V N).trans (h N le_rfl)⟩

theorem all_sources (t : invariant s T) :
    {V | T ≤ V ∧ invariant s V ∧ ∃ p : Process A,
      IsLeast (scores s c p T) (objective s c p T V)}.Countable := by
  refine (countable s c T).mono ?_
  rintro V ⟨tv,v,p,h⟩
  exact listed s c p t v tv h

end CatalogueSection

/-! ## An exact finite search with a codimension bound -/

section FiniteSection

variable {K : Type*} [Fintype K] {A : Type*} {V T : Plane K}
section TableClosure
variable (s : A → RatioMark K) (c : A → Space K)

def close (s : A → RatioMark K) (X : Plane K) : Plane K :=
  sInf {W | X ≤ W ∧ invariant s W}

theorem unit (X : Plane K) : X ≤ close s X := le_sInf fun _ h => h.1

theorem close_le (X : Plane K) (v : invariant s V) (hv : X ≤ V) :
    close s X ≤ V := sInf_le ⟨hv,v⟩

theorem close_inv (X : Plane K) : invariant s (close s X) := by
  intro a x hx
  apply Submodule.mem_sInf.mpr
  intro Y hY
  exact hY.2 a x ((close_le s X hY.2 hY.1) hx)

variable [Nonempty A]

/-- The catalogue at one length is defined without a probability measure. -/
def choices (T : Plane K) (n : ℕ) : Set (Plane K) :=
  range fun f : Table A n => close s (decode s c T n f)

theorem finite_choices [Finite A] (T : Plane K) (n : ℕ) : (choices s c T n).Finite :=
  finite_range _

theorem admissible (T : Plane K) (n : ℕ) (h : V ∈ choices s c T n) :
    T ≤ V ∧ invariant s V := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨(show T ≤ decode s c T n f from le_sup_left).trans (unit s _),close_inv _ _⟩

end TableClosure

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

theorem choice_bill {n : ℕ} (v : invariant s V) (tv : T ≤ V) :
    ∃ W ∈ choices s c T n, W ≤ V ∧ bill p s c n W = bill p s c n V := by
  let W := close s (recover s c T n V)
  have le : W ≤ V := close_le s _ v (recover_le s c tv n)
  have mem : W ∈ choices s c T n :=
    ⟨pairs s c n V,congrArg (close s) (reconstruct s c T V n)⟩
  refine ⟨W,mem,le,?_⟩
  have e : shadow s c n W = shadow s c n V := by
    apply Cells.ext
    intro x
    ext y
    rw [shadow_eq,shadow_eq]
    exact ⟨fun h z => le (h z),fun h z => unit s _ (collision_mem s c T ⟨y,x,h,z,rfl⟩)⟩
  rw [bill,bill,e]

theorem finite_scan (positive : 0 < Natural.chi p s) (t : invariant s T) (n : ℕ) :
    IsLeast (trial p s c T n '' choices s c T n) (optimum p s c T n) := by
  obtain ⟨V,tv,v,e,least,_⟩ := selector p s c positive t n
  have low : optimum p s c T n ∈ lowerBounds (trial p s c T n '' choices s c T n) := by
    rintro _ ⟨W,h,rfl⟩
    obtain ⟨tw,w⟩ := admissible s c T n h
    exact least.2 ⟨W,tw,average_fixed _ w⟩
  refine ⟨?_,low⟩
  obtain ⟨W,h,le,b⟩ := choice_bill p s c (n := n) v tv
  refine ⟨W,h,le_antisymm (?_ : trial p s c T n W ≤ optimum p s c T n)
    (low (mem_image_of_mem _ h))⟩
  rw [←e,trial,trial,b]
  exact add_le_add (sub_le_sub (Nat.cast_le.mpr (Submodule.finrank_mono le)) le_rfl) le_rfl

end FiniteSection

section SparseSection

variable {K A : Type*} [Fintype K] [Nonempty A]
    (s : A → RatioMark K) (c : A → Space K) {n m : ℕ} {T U V W : Plane K}

abbrev Witness (A : Type*) (n m : ℕ) := Fin m → Word A n × Word A n

def picked (f : Witness A n m) : Table A n :=
  fun x y => ∃ i, f i = (x,y)

theorem read_le (P : Table A n) :
    decode s c T n P ≤ W ↔ T ≤ W ∧ ∀ x y, P x y → pairs s c n W x y := by
  rw [decode,sup_le_iff,Submodule.span_le]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h x y p z => h ⟨x,y,p,z,rfl⟩
  intro h d hd
  obtain ⟨x,y,p,z,rfl⟩ := hd
  exact h x y p z

theorem picked_le (f : Witness A n m) :
    decode s c T n (picked f) ≤ W ↔
      T ≤ W ∧ ∀ i, pairs s c n W (f i).1 (f i).2 := by
  rw [read_le]
  refine and_congr_right fun _ => ⟨fun h i => h _ _ ⟨i,rfl⟩,?_⟩
  rintro h x y ⟨i,e⟩
  simpa only [e] using h i

theorem decode_cons (x y : Word A n) (f : Witness A n m) (T : Plane K) :
    decode s c T n (picked (Fin.cons (x,y) f)) =
      decode s c (decode s c T n (fun u v => u = x ∧ v = y)) n (picked f) := by
  suffices r : ∀ W, decode s c T n (picked (Fin.cons (x,y) f)) ≤ W ↔
      decode s c (decode s c T n (fun u v => u = x ∧ v = y)) n (picked f) ≤ W from
    le_antisymm ((r _).mpr le_rfl) ((r _).mp le_rfl)
  intro W
  rw [picked_le,picked_le,read_le]
  constructor
  · rintro ⟨tv,h⟩
    refine ⟨⟨tv,?_⟩,fun i => ?_⟩
    · rintro _ _ ⟨rfl,rfl⟩
      simpa using h 0
    simpa using h i.succ
  rintro ⟨⟨tv,u⟩,h⟩
  refine ⟨tv,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa using u x y ⟨rfl,rfl⟩
  | succ j => simpa using h j

theorem sparse_aux (P : Table A n) (t : T ≤ W) (w : W ≤ decode s c T n P)
    (budget : finrank ℝ (decode s c T n P) ≤ finrank ℝ W + m) :
    ∃ f : Witness A n m, decode s c W n (picked f) = decode s c T n P := by
  induction m generalizing W with
  | zero =>
    obtain ⟨a⟩ : Nonempty A := inferInstance
    refine ⟨fun _ => (fun _ => a,fun _ => a),le_antisymm
      ((picked_le s c _).mpr ⟨w,fun i => i.elim0⟩) ?_⟩
    have eq := Submodule.eq_of_le_of_finrank_le w (by simpa using budget)
    exact eq.ge.trans le_sup_left
  | succ m ih =>
    by_cases eq : W = decode s c T n P
    · obtain ⟨a⟩ : Nonempty A := inferInstance
      refine ⟨fun _ => (fun _ => a,fun _ => a),le_antisymm
        ((picked_le s c _).mpr ⟨w,?_⟩) (eq.ge.trans le_sup_left)⟩
      intro i z
      simp [diff]
    have miss : ¬ (∀ x y, P x y → pairs s c n W x y) :=
      fun h => eq (le_antisymm w ((read_le s c P).mpr ⟨t,h⟩))
    push Not at miss
    obtain ⟨x,y,p,h⟩ := miss
    let Y := decode s c W n (fun u v => u = x ∧ v = y)
    have wy : W < Y := by
      refine lt_of_le_not_ge le_sup_left (fun le => h ?_)
      exact ((read_le s c _).mp le).2 x y ⟨rfl,rfl⟩
    have yd : Y ≤ decode s c T n P := by
      refine (read_le s c _).mpr ⟨w,?_⟩
      rintro _ _ ⟨rfl,rfl⟩
      exact ((read_le s c P).mp (le_refl (decode s c T n P))).2 _ _ p
    have bigger := Submodule.finrank_lt_finrank_of_lt wy
    obtain ⟨f,e⟩ := ih (t.trans wy.le) yd (by omega)
    exact ⟨Fin.cons (x,y) f,(decode_cons s c x y f W).trans e⟩

end SparseSection

section MenuSection

variable {K A : Type*} [Fintype K] [Nonempty A]
    (s : A → RatioMark K) (c : A → Space K) {n m : ℕ} {T V : Plane K}

/-- At most the relative dimension many pairs suffice. Empty slots may be
filled with equal words. This statement does not use any rotations. -/
theorem sparse (P : Table A n) (h : finrank ℝ (decode s c T n P) ≤ finrank ℝ T + m) :
    ∃ f : Witness A n m, decode s c T n (picked f) = decode s c T n P :=
  sparse_aux s c P le_rfl le_sup_left h

def budget (T : Plane K) := finrank ℝ (Space K) - finrank ℝ T

theorem menu (T : Plane K) (n : ℕ) :
    choices s c T n = range fun f : Witness A n (budget T) =>
      close s (decode s c T n (picked f)) := by
  ext W
  constructor
  · rintro ⟨P,rfl⟩
    have cost : finrank ℝ (decode s c T n P) ≤ finrank ℝ T + budget T := by
      unfold budget
      rw [Nat.add_sub_of_le T.finrank_le]
      exact Submodule.finrank_le _
    obtain ⟨f,e⟩ := sparse s c P cost
    exact ⟨f,congrArg (close s) e⟩
  rintro ⟨f,rfl⟩
  exact ⟨picked f,rfl⟩

theorem menu_size [Fintype A] (T : Plane K) (n : ℕ) :
    (choices s c T n).ncard ≤ Fintype.card A ^ (2 * n * budget T) := by
  rw [menu,←image_univ]
  refine (ncard_image_le (finite_univ)).trans ?_
  rw [ncard_univ,Nat.card_eq_fintype_card]
  simp only [Witness,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  rw [pow_mul, two_mul, pow_add]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem sparse_scan (p : Process A) (positive : 0 < Natural.chi p s)
    (t : invariant s T) (n : ℕ) :
    IsLeast (range fun f : Witness A n (budget T) =>
      trial p s c T n (close s (decode s c T n (picked f)))) (optimum p s c T n) := by
  have least := finite_scan p s c positive t n
  rw [menu,←range_comp] at least
  exact least

theorem sparse_optimal (p : Process A) (t : invariant s T) (v : invariant s V) (tv : T ≤ V)
    (least : IsLeast (scores s c p T) (objective s c p T V)) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Witness A n (finrank ℝ V - finrank ℝ T),
        decode s c T n (picked f) = V := by
  obtain ⟨N,h⟩ := rigidity s c p t v tv least
  filter_upwards [eventually_ge_atTop N] with n hn
  have e := (reconstruct s c T V n).trans (h n hn)
  obtain ⟨f,u⟩ := sparse (T := T) (m := finrank ℝ V - finrank ℝ T) s c
    (pairs s c n V) (by rw [e];omega)
  exact ⟨f,u.trans e⟩

end MenuSection

/-! ## Two finite-height submodularity lemmas -/

section Stability

variable {X : Type*} [Lattice X] {D : Set X} {f : X → ℝ} {a : ℝ}

/-- In finite height, every sufficiently good candidate contains the least
minimizer. The neighborhood is in score, not in the Grassmannian. -/
theorem floor_gap (rank : X → ℕ) (strict : StrictMono rank)
    (meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D)
    (join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D)
    (submod : ∀ V ∈ D, ∀ W ∈ D, f (V ⊓ W) + f (V ⊔ W) ≤ f V + f W)
    (least : IsLeast (f '' D) a) :
    ∃ V ∈ D, f V = a ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ D, f W < a + δ → V ≤ W := by
  let near (k : ℕ) := ∀ ε : ℝ, 0 < ε → ∃ W ∈ D, rank W ≤ k ∧ f W < a + ε
  have attained : ∃ k, near k := by
    obtain ⟨C,c,e⟩ := least.1
    exact ⟨rank C,fun _ h => ⟨C,c,le_rfl,e.trans_lt (lt_add_of_pos_right a h)⟩⟩
  let k := Nat.find attained
  have approach : near k := Nat.find_spec attained
  have gap : ∃ η : ℝ, 0 < η ∧ ∀ W ∈ D, f W < a + η → k ≤ rank W := by
    by_contra! bad
    obtain ⟨X,_,_,h⟩ := bad 1 one_pos
    have smaller : near (k-1) := by
      intro ε pos
      obtain ⟨Y,y,g,b⟩ := bad ε pos
      exact ⟨Y,y,by omega,g⟩
    exact (show k - 1 < k by omega).not_ge (Nat.find_min' attained smaller)
  obtain ⟨η,pos,gap⟩ := gap
  obtain ⟨V,v,d,g⟩ := approach (η/2) (half_pos pos)
  have below (W) (w : W ∈ D) (h : f W < a + η/2) : V ≤ W := by
    have b : a ≤ f (V ⊔ W) := least.2 (mem_image_of_mem f (join V v W w))
    have m := gap _ (meet V v W w)
      (show f (V ⊓ W) < a + η by linarith only [g,h,b,submod V v W w])
    by_contra bad
    have small : V ⊓ W < V := inf_lt_left.mpr bad
    exact (strict small).not_ge (d.trans m)
  refine ⟨V,v,?_,η/2,half_pos pos,below⟩
  refine le_antisymm ?_ (least.2 (mem_image_of_mem _ v))
  by_contra! bad
  obtain ⟨W,w,r,h⟩ := approach (min (η/2) (f V - a))
    (lt_min (half_pos pos) (sub_pos.mpr bad))
  have lt : f W < f V := by linarith only [h,min_le_right (η/2) (f V - a)]
  have le := below W w (h.trans_le (add_le_add le_rfl (min_le_left _ _)))
  have str := le.lt_of_ne (fun e => lt.ne (congrArg f e.symm))
  exact (strict str).not_ge (r.trans (gap V v (by linarith only [g,pos])))

theorem gap (rank : X → ℕ) (strict : StrictMono rank) (N : ℕ) (bound : ∀ V, rank V ≤ N)
    (meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D)
    (join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D)
    (submod : ∀ V ∈ D, ∀ W ∈ D, f (V ⊓ W) + f (V ⊔ W) ≤ f V + f W)
    (least : IsLeast (f '' D) a) :
    ∃ L ∈ D, ∃ U ∈ D, f L = a ∧ f U = a ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ D, f W < a + δ → L ≤ W ∧ W ≤ U := by
  obtain ⟨L,l,e,r,pr,h⟩ := floor_gap rank strict meet join submod least
  let co : Xᵒᵈ → ℕ := fun W => N - rank (OrderDual.ofDual W)
  have mono : StrictMono co := by
    intro V W h
    have d := strict (show OrderDual.ofDual W < OrderDual.ofDual V from h)
    have b := bound (OrderDual.ofDual V)
    unfold co
    omega
  have reverse : ∀ V ∈ D, ∀ W ∈ D, f (V ⊔ W) + f (V ⊓ W) ≤ f V + f W :=
    fun V v W w => (add_comm _ _).trans_le (submod V v W w)
  obtain ⟨U,u,b,t,pt,k⟩ := floor_gap (X := Xᵒᵈ) (D := D) (f := f)
    co mono join meet reverse least
  refine ⟨L,l,U,u,e,b,min r t,lt_min pr pt,fun W w x => ?_⟩
  exact ⟨h W w (x.trans_le (add_le_add le_rfl (min_le_left _ _))),
    k W w (x.trans_le (add_le_add le_rfl (min_le_right _ _)))⟩

end Stability

section Cost

variable {X : Type*} [Lattice X] {D S : Set X} {f : X → ℝ} {a b : ℝ}

/-- Force all the constraints from a set of candidates at the cost of
at most one extra excess per strict decrease in dimension. -/
theorem meet_cost (rank : X → ℕ) (strict : StrictMono rank)
    (meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D)
    (join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D)
    (submod : ∀ V ∈ D, ∀ W ∈ D, f (V ⊓ W) + f (V ⊔ W) ≤ f V + f W)
    (floor : ∀ V ∈ D, a ≤ f V) (live : S.Nonempty)
    (small : ∀ W ∈ S, W ∈ D ∧ f W ≤ b) (N : ℕ) (cap : ∀ X, rank X ≤ N) :
    ∃ Y ∈ D, IsGLB S Y ∧ f Y - a ≤ (N + 1 : ℝ) * (b - a) := by
  obtain ⟨V,v⟩ := live
  have pos := sub_nonneg.mpr ((floor _ (small V v).1).trans (small V v).2)
  let good := fun n : ℕ => ∃ Y ∈ D, rank Y = n ∧ (∀ Z ∈ lowerBounds S, Z ≤ Y) ∧
    f Y - a ≤ (N + 1 - (n:ℝ)) * (b - a)
  have exists_good : ∃ n, good n := by
    refine ⟨rank V,V,(small V v).1,rfl,fun _ h => h v,?_⟩
    have h : (rank V:ℝ) ≤ N := by exact_mod_cast cap V
    exact (sub_le_sub (small V v).2 le_rfl).trans
      (le_mul_of_one_le_left pos (by linarith only [h]))
  obtain ⟨Y,y,r,g,h⟩ := Nat.find_spec exists_good
  refine ⟨Y,y,⟨?_,fun Z z => g Z z⟩,
    h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) pos)⟩
  intro W w
  by_contra bad
  have lt : rank (Y ⊓ W) < Nat.find exists_good :=
    (strict (show Y ⊓ W < Y from inf_lt_left.mpr bad)).trans_eq r
  apply (Nat.find_min exists_good lt)
  refine ⟨Y ⊓ W,meet Y y W (small _ w).1,rfl,fun Z z => le_inf (g Z z) (z w),?_⟩
  have improve : (rank (Y ⊓ W):ℝ) + 1 ≤ Nat.find exists_good := by exact_mod_cast lt
  have d := submod Y y W (small _ w).1
  have j := floor _ (join Y y W (small _ w).1)
  nlinarith only [d,j,h,(small W w).2,
    mul_le_mul_of_nonneg_right improve pos]

theorem ends_cost (rank : X → ℕ) (strict : StrictMono rank)
    (meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D)
    (join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D)
    (submod : ∀ V ∈ D, ∀ W ∈ D, f (V ⊓ W) + f (V ⊔ W) ≤ f V + f W)
    (floor : ∀ V ∈ D, a ≤ f V) (live : S.Nonempty)
    (small : ∀ W ∈ S, W ∈ D ∧ f W ≤ b) (N : ℕ) (cap : ∀ X, rank X ≤ N) :
    ∃ L ∈ D, ∃ U ∈ D, IsGLB S L ∧ IsLUB S U ∧
      f L - a ≤ (N + 1 : ℝ) * (b - a) ∧ f U - a ≤ (N + 1 : ℝ) * (b - a) := by
  obtain ⟨L,l,gl,fl⟩ := meet_cost rank strict meet join submod floor live small N cap
  let co : Xᵒᵈ → ℕ := fun W => N - rank (OrderDual.ofDual W)
  have mono : StrictMono co := by
    intro V W h
    have d := strict (show OrderDual.ofDual W < OrderDual.ofDual V from h)
    have c := cap (OrderDual.ofDual V)
    unfold co
    omega
  have reverse : ∀ V ∈ D, ∀ W ∈ D, f (V ⊔ W) + f (V ⊓ W) ≤ f V + f W :=
    fun V v W w => (add_comm _ _).trans_le (submod V v W w)
  obtain ⟨U,u,gu,fu⟩ := meet_cost (X := Xᵒᵈ) (D := D) (S := S) (f := f)
    co mono join meet reverse floor live small N (fun _ => Nat.sub_le _ _)
  exact ⟨L,l,U,u,gl,gu,fl,fu⟩

end Cost

/-! ## Uniform trapping and eventual equality -/

section EndsSection

variable {K : Type*} [Fintype K] {A : Type*}
  {s : A → RatioMark K} {V W : Plane K}

def rotations (s : A → RatioMark K) (V : Plane K) : Set (Plane K) :=
  range (fun g : Frame s => shiftPlane g.val V)

theorem unturned (s : A → RatioMark K) (V : Plane K) : V ∈ rotations s V := by
  refine ⟨1,?_⟩
  ext x
  rw [shift_mem]
  rfl

theorem fixed_below (h : IsGLB (rotations s V) W) : invariant s W := by
  intro a x hx
  let g : Frame s := ⟨(s a).unitaryPart,
    (Nearby.generated s).le_topologicalClosure (Nearby.letters s a)⟩
  have move : shiftPlane g.val W ≤ W := by
    apply h.2
    rintro _ ⟨u,rfl⟩
    have low := h.1 (show shiftPlane (g⁻¹ * u).val V ∈ rotations s V from ⟨_,rfl⟩)
    have step : shiftPlane g.val W ≤ shiftPlane g.val (shiftPlane (g⁻¹ * u).val V) :=
      Submodule.map_mono low
    rw [←shift_mul,←Subgroup.coe_mul,mul_inv_cancel_left] at step
    exact step
  exact move ⟨x,hx,rfl⟩

theorem fixed_above (h : IsLUB (rotations s V) W) : invariant s W := by
  apply invariant_of_le
  intro U hu
  let g : Frame s := ⟨U,hu⟩
  apply h.2
  rintro _ ⟨u,rfl⟩
  have high := h.1 (show shiftPlane (g⁻¹ * u).val V ∈ rotations s V from ⟨_,rfl⟩)
  have step : shiftPlane g.val (shiftPlane (g⁻¹ * u).val V) ≤ shiftPlane g.val W :=
    Submodule.map_mono high
  rw [←shift_mul,←Subgroup.coe_mul,mul_inv_cancel_left] at step
  exact step

end EndsSection

section BracketSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone
variable {T : Plane K}

variable {p s c} {D : ℝ}

def best (p : Process A) (s : A → RatioMark K) (c : A → Space K)
    (T : Plane K) (D : ℝ) (W : Plane K) : Prop :=
  T ≤ W ∧ invariant s W ∧ objective s c p T W = D

theorem limit_gap (positive : 0 < Natural.chi p s) (least : IsLeast (scores s c p T) D) :
    ∃ L U, best p s c T D L ∧ best p s c T D U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ W, T ≤ W → invariant s W →
        objective s c p T W < D + δ → L ≤ W ∧ W ≤ U := by
  let B : Set (Plane K) := {V | T ≤ V ∧ invariant s V}
  have im : objective s c p T '' B = scores s c p T := by
    ext x
    constructor
    · rintro ⟨V,⟨v,i⟩,rfl⟩
      exact ⟨V,v,i,rfl⟩
    rintro ⟨V,v,i,rfl⟩
    exact ⟨V,⟨v,i⟩,rfl⟩
  rw [←im] at least
  obtain ⟨L,l,U,u,fl,fu,δ,q,h⟩ := gap (D := B) (f := objective s c p T)
    (fun V : Plane K => finrank ℝ V)
    (fun _ _ lt => Submodule.finrank_lt_finrank_of_lt lt)
    (finrank ℝ (Space K)) (fun V => V.finrank_le)
    (fun _ v _ w => ⟨le_inf v.1 w.1,inv_inf v.2 w.2⟩)
    (fun _ v _ w => ⟨v.1.trans le_sup_left,inv_sup v.2 w.2⟩)
    (fun _ v _ w => objective_submodular p positive v.2 w.2) least
  exact ⟨L,U,⟨l.1,l.2,fl⟩,⟨u.1,u.2,fu⟩,δ,q,fun W w i => h W ⟨w,i⟩⟩

theorem bracket (positive : 0 < Natural.chi p s) (t : invariant s T)
    (least : IsLeast (scores s c p T) D) {n : ℕ} (hn : n ≠ 0) (tv : T ≤ V) :
    let loss := (finrank ℝ (Space K) + 1 : ℝ) * (average s (trial p s c T n) V - D)
    ∃ L U, T ≤ L ∧ L ≤ V ∧ V ≤ U ∧ invariant s L ∧ invariant s U ∧
      objective s c p T L - D ≤ loss ∧ objective s c p T U - D ≤ loss := by
  let F := trial p s c T n
  let f := average s F
  have bound : ∀ W ∈ Ici T, D ≤ f W := (from_least p s c positive t least).1 n hn
  have ok : ∀ W ∈ rotations s V, W ∈ Ici T ∧ f W ≤ f V := by
    rintro _ ⟨g,rfl⟩
    have keep : shiftPlane g.val T ≤ shiftPlane g.val V := Submodule.map_mono tv
    rw [shift_eq t g.property] at keep
    exact ⟨keep,(average_move F V g).le⟩
  have meet : ∀ X ∈ Ici T, ∀ Y ∈ Ici T, X ⊓ Y ∈ Ici T :=
    fun _ x _ y => le_inf (show T ≤ _ from x) (show T ≤ _ from y)
  have join : ∀ X ∈ Ici T, ∀ Y ∈ Ici T, X ⊔ Y ∈ Ici T :=
    fun X x _ _ => (show T ≤ X from x).trans le_sup_left
  obtain ⟨L,l,U,_,gl,gu,fl,fu⟩ := ends_cost (fun W : Plane K => finrank ℝ W)
    (fun _ _ lt => Submodule.finrank_lt_finrank_of_lt lt) meet join
    (fun X _ Y _ => average_submodular (trial_ready p s c T n)
      (trial_submodular p s c positive T n) X Y)
    bound ⟨V,unturned s V⟩ ok (finrank ℝ (Space K)) (fun W => W.finrank_le)
  have y := fixed_below gl
  have z := fixed_above gu
  have comp : ∀ W, invariant s W → objective s c p T W ≤ f W := by
    intro W w
    unfold f
    rw [average_fixed F w]
    exact objective_le p s c positive T w hn
  exact ⟨L,U,l,gl.1 (unturned s V),gu.1 (unturned s V),y,z,
    (sub_le_sub (comp L y) (le_refl D)).trans fl,
    (sub_le_sub (comp U z) (le_refl D)).trans fu⟩

end BracketSection

section LockSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone
variable {T : Plane K}

variable {p s c} {D : ℝ}

/-- A single score gap works for every positive length and for arbitrary
test directions. Only the two bounding planes have to be invariant. -/
theorem trapping (positive : 0 < Natural.chi p s) (t : invariant s T)
    (least : IsLeast (scores s c p T) D) :
    ∃ L U, best p s c T D L ∧ best p s c T D U ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, n ≠ 0 → ∀ V, T ≤ V →
        average s (trial p s c T n) V < D + ε → L ≤ V ∧ V ≤ U := by
  obtain ⟨L,U,l,u,δ,r,h⟩ := limit_gap positive least
  let M : ℝ := finrank ℝ (Space K) + 1
  have m : 0 < M := by unfold M; positivity
  refine ⟨L,U,l,u,δ / M,div_pos r m,?_⟩
  intro n hn V tv hv
  obtain ⟨Y,Z,y,yv,vz,i,j,low,high⟩ := bracket positive t least hn tv
  have loss : M * (average s (trial p s c T n) V - D) < δ := by
    rw [mul_comm,←lt_div_iff₀ m]
    linarith only [hv]
  have sy := low.trans_lt loss
  have sz := high.trans_lt loss
  exact ⟨(h Y y i (by linarith only [sy])).1.trans yv,
    vz.trans (h Z (tv.trans vz) j (by linarith only [sz])).2⟩

/-- For a unique optimal kernel, near-optimality at any scale forces exact
equality. In particular all sufficiently late minimizers agree. -/
theorem locking (positive : 0 < Natural.chi p s) (t : invariant s T)
    (least : IsLeast (scores s c p T) D) {X : Plane K}
    (unique : ∀ V, best p s c T D V → V = X) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, n ≠ 0 → ∀ V, T ≤ V →
      average s (trial p s c T n) V < D + ε → V = X) ∧
    ∀ᶠ n in atTop, ∀ V, T ≤ V →
      (average s (trial p s c T n) V = optimum p s c T n ↔ V = X) := by
  obtain ⟨L,U,l,u,ε,e,h⟩ := trapping positive t least
  have lock : ∀ n : ℕ, n ≠ 0 → ∀ V, T ≤ V →
      average s (trial p s c T n) V < D + ε → V = X := by
    intro n hn V v near
    obtain ⟨a,b⟩ := h n hn V v near
    rw [unique L l] at a
    rw [unique U u] at b
    exact le_antisymm b a
  refine ⟨⟨ε,e,lock⟩,?_⟩
  have late := (converge positive t least).eventually
    (gt_mem_nhds (lt_add_of_pos_right D e))
  filter_upwards [late,eventually_gt_atTop (0 : ℕ)] with n small hn
  have eq : ∀ V, T ≤ V → average s (trial p s c T n) V = optimum p s c T n → V = X :=
    fun V v opt => lock n hn.ne' V v (opt.trans_lt small)
  intro V v
  refine ⟨eq V v,fun vx => ?_⟩
  obtain ⟨W,w,i,o,_⟩ := selector p s c positive t n
  have opt := (average_fixed _ i).trans o
  rwa [vx,←eq W w opt]

end LockSection

/-! ## The dimension theorem for the given similarities -/

section ConclusionsSection

variable {K : Type*} [Fintype K] {A : Type*}
  {V W : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)

open Cone
variable {T : Plane K}

/-- The base, the underlying similarities and the process are the inputs.
In particular there is no assumption on the entropy of the rotations and
no convergence assumption for the directional optimization problem. -/
structure Conclusions (T : Plane K) (D : ℝ) : Prop where
  dimension : Ball.Hausdorff ((law s c p).map (perpendicular T)) D
  formula : IsLeast (scores s c p T) D
  averaged : Recovered p s c T D
  search : ∀ n : ℕ, n ≠ 0 →
    IsLeast (range fun f : Witness A n (budget T) =>
      trial p s c T n (close s (decode s c T n (picked f)))) (optimum p s c T n)
  size : ∀ n : ℕ, (choices s c T n).ncard ≤ Fintype.card A ^ (2 * n * budget T)
  certificate : ∀ V, best p s c T D V →
    ∀ᶠ n : ℕ in atTop, ∃ f : Witness A n (finrank ℝ V - finrank ℝ T),
      decode s c T n (picked f) = V
  bounds : ∃ L U, best p s c T D L ∧ best p s c T D U ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, n ≠ 0 → ∀ V, T ≤ V →
      average s (trial p s c T n) V < D + ε → L ≤ V ∧ V ≤ U
  unique : ∀ X, (∀ V, best p s c T D V → V = X) →
    ∀ᶠ n in atTop, ∀ V, T ≤ V →
      (average s (trial p s c T n) V = optimum p s c T n ↔ V = X)

theorem directions (ρ : A → ℝ) (U : A → Module.End ℝ (Space K))
    (b : A → Space K) (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1)
    (iso : ∀ i x, ‖U i x‖ = ‖x‖) (hp : p.Positive)
    (span : affineSpan ℝ (Set.range (coding (RatioMark.maps ρ U pos small iso) b)) = ⊤) :
    let marks := RatioMark.maps ρ U pos small iso
    Report marks b p ∧ fibres marks b p ∧
    ∀ T, invariant marks T → Conclusions p marks b T (projected marks b p T) := by
  obtain ⟨h,f,a⟩ := spanning_formula pos small iso p hp b span
  refine ⟨h,f,fun T t => ?_⟩
  have least := a T t
  refine ⟨h.quotient T t,least,from_least p _ b h.positive t least,
    fun n _ => sparse_scan _ b p h.positive t n,menu_size _ b T,?_,
    trapping h.positive t least,fun _ u => (locking h.positive t least u).2⟩
  rintro V ⟨tv,v,e⟩
  rw [←e] at least
  exact sparse_optimal _ b p t v tv least

end ConclusionsSection

/-! ## Sharpness for independent binary coordinates -/

namespace Dyadic
open Line

abbrev Bit := Fin 2
abbrev Digit := Bit → Bit
abbrev E := Space Bit
abbrev AxisLine := Plane Bit

def coin : Measure Digit := ProbabilityTheory.uniformOn univ

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def source := bernoulli coin

theorem mass (a : Digit) : coin.real {a} = 1/4 := by
  rw [measureReal_def,coin,ProbabilityTheory.uniformOn_univ]
  norm_num [Digit,Bit,Fintype.card_fun]

def marks : Digit → RatioMark Bit :=
  RatioMark.maps (fun _ => 1/2) (fun _ => 1) (by intros; norm_num)
    (by intros; norm_num) (by intros; rfl)

def offsets (a : Digit) : E := WithLp.toLp 2 (fun j => (a j : ℝ) / 2)

theorem decay : Natural.chi source marks = 1 := by
  change (∫ _ : Path Digit, CutOverlaps.bits (1/2) ∂source.law) = _
  rw [integral_const,probReal_univ,one_smul,CutOverlaps.bits,one_div,Real.log_inv,neg_neg]
  exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem fixed (V : AxisLine) : invariant marks V := by
  intro a x hx
  have h := (marks a).act_unitary x
  have e : (marks a).unitaryPart x = x := by
    exact smul_right_injective E (marks a).pos.ne' h.symm
  exact e.symm ▸ hx

def digits : ℕ → Path Digit → Bit → ℕ
  | 0,_,_ => 0
  | n+1,x,j => 2 * digits n x j + (x n j).val

theorem bound (n : ℕ) (x : Path Digit) (j : Bit) : digits n x j < 2^n := by
  induction n with
  | zero => simp [digits]
  | succ n h =>
    rw [digits,pow_succ]
    have : (x n j).val < 2 := (x n j).isLt
    omega

theorem action (n : ℕ) (x : Path Digit) (z : E) (j : Bit) :
    (2:ℝ)^n * atWord marks offsets n x z j = (digits n x j:ℝ) + z j := by
  induction n generalizing z with
  | zero => simp [atWord,multiply,digits]; rfl
  | succ n h =>
    let y : E := offsets (x n) + (1/2:ℝ) • z
    change (2:ℝ)^(n+1) * atWord marks offsets n x y j = _
    rw [pow_succ',mul_assoc,h,digits]
    change 2 * ((digits n x j:ℝ) + ((x n j:ℝ) / 2 + 1/2*z j)) = _
    push_cast
    ring

theorem recover_word (n : ℕ) (x y : Path Digit)
    (e : ∀ j, digits n x j = digits n y j) : block 0 n x = block 0 n y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have a (j : Bit) : digits n x j = digits n y j ∧ (x n j).val = (y n j).val := by
      have h := e j
      rw [digits,digits] at h
      have hx : (x n j).val < 2 := (x n j).isLt
      have hy : (y n j).val < 2 := (y n j).isLt
      omega
    have last : x n = y n := funext fun j => Fin.ext (a j).2
    have b := ih fun j => (a j).1
    funext i
    by_cases hi : i.val < n
    · exact congrFun b ⟨i.val,hi⟩
    simp [MobiusOverlaps.Cuts.block,show i.val = n by omega,last]

def R (V : AxisLine) := rateOf (induced marks offsets V) source
def value (V : AxisLine) := objective marks offsets source ⊥ V

theorem value_eq (V : AxisLine) : value V = (finrank ℝ V : ℝ) + R V := by
  simp [value,objective,decay,R]

theorem diff_eval (n) (x y : Path Digit) (z : E) (j : Bit) :
    (2:ℝ)^n * diff marks offsets n x y z j =
      (digits n x j:ℝ) - (digits n y j:ℝ) := by
  change (2:ℝ)^n * (atWord marks offsets n x z j - atWord marks offsets n y z j) = _
  rw [mul_sub,action,action,add_sub_add_right_eq_sub]

theorem full_cell (n) (x : Path Digit) :
    (productLabel (induced marks offsets ⊥) n).atPoint x =
      MobiusOverlaps.Cuts.cylinder 0 (block 0 n x) := by
  ext y
  constructor
  · intro h
    rw [quotient_cells_iff inv_bot] at h
    have e : diff marks offsets n y x 0 = 0 := h 0
    apply recover_word
    intro j
    have a := diff_eval n y x 0 j
    rw [e] at a
    change (2:ℝ)^n * 0 = _ at a
    rw [mul_zero,eq_comm,sub_eq_zero] at a
    exact_mod_cast a
  intro h
  rw [product_eq]
  exact multiply_depends _ n h

theorem base_entropy (n : ℕ) :
    entropyOf source (productLabel (induced marks offsets ⊥) n) = (2:ℝ)*n := by
  let X := productLabel (induced marks offsets ⊥) n
  have h : Cells.score source.law univ X (Cells.trivialCells Digit) =
      fun _ => (2:ℝ) * n := by
    funext x
    rw [one_score]
    unfold X
    rw [full_cell]
    change CutOverlaps.bits ((Line.independent coin).real
      (MobiusOverlaps.Cuts.cylinder 0 (block 0 n x))) = _
    rw [Iid.probability,Iid.weight]
    simp only [mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have nz := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    rw [CutOverlaps.bits,Real.log_pow,one_div,Real.log_inv,
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    field_simp
  rw [entropyOf,Cells.entropy,show productLabel (induced marks offsets ⊥) n = X from rfl,
    h,Measure.restrict_univ,integral_const,probReal_univ,one_smul]

theorem base : value ⊥ = 2 := by
  rw [value_eq,finrank_bot,Nat.cast_zero,zero_add]
  apply tendsto_nhds_unique (rate_limit _ source)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [base_entropy,mul_div_cancel_right₀ _ (by positivity)]

theorem ceiling : value ⊤ = 2 := by
  rw [value_eq,R,top_rate,add_zero]
  simp [Space,Bit]

abbrev Whole := ℕ × ℕ

def coeff (a : Whole) : ℝ := (a.1:ℝ) - (a.2:ℝ)

def form (a b : Whole) : E →ₗ[ℝ] ℝ where
  toFun x := coeff a * x 0 + coeff b * x 1
  map_add' x y := by simp [mul_add]; ring
  map_smul' t x := by simp; ring

def rational (V : AxisLine) := ∃ a b, form a b ≠ 0 ∧ V = (form a b).ker

theorem rank {a b : Whole} (h : form a b ≠ 0) : finrank ℝ (form a b).ker = 1 := by
  have e := Module.Dual.finrank_ker_add_one_of_ne_zero h
  have two : finrank ℝ E = 2 := by simp [E,Space,Bit]
  omega

theorem apply_zero (a b : Whole) (x y : ℝ) :
    form a b (WithLp.toLp 2 (![x,y] : Bit → ℝ)) = coeff a * x + coeff b * y := rfl

theorem nz {a b : Whole} (h : coeff a ≠ 0 ∨ coeff b ≠ 0) : form a b ≠ 0 := by
  intro bad
  rcases h with ha|hb
  · apply ha
    have e := apply_zero a b 1 0
    simpa [bad] using e.symm
  apply hb
  have e := apply_zero a b 0 1
  simpa [bad] using e.symm

/-- Shift a signed integer linear form into a finite nonnegative interval. -/
def reading (a : Whole) (n : ℕ) (k : ℕ) :=
  a.1 * k + a.2 * (2^n - k)

def result (a b : Whole) (n : ℕ) (w : Path Digit) :=
  reading a n (digits n w 0) + reading b n (digits n w 1)

def size (a b : Whole) := a.1+a.2+b.1+b.2+1

theorem result_lt (a b : Whole) (n : ℕ) (w : Path Digit) :
    result a b n w < size a b * 2^n := by
  have h (q : Whole) (i : Bit) : reading q n (digits n w i) ≤
      q.1 * 2^n + q.2 * 2^n :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (bound n w i).le)
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  unfold result size
  simp only [add_mul,one_mul]
  have e := Nat.add_le_add (h a 0) (h b 1)
  have pos : 0 < (2:ℕ)^n := by positivity
  omega

theorem reading_value (q : Whole) (n : ℕ) (k : ℕ) (h : k ≤ 2^n) :
    (reading q n k : ℝ) = coeff q * k + q.2 * (2:ℝ)^n := by
  unfold reading coeff
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem cost_difference (a b : Whole) (n : ℕ) (x y : Path Digit) (z : E) :
    (2:ℝ)^n * form a b (diff marks offsets n x y z) =
    (result a b n x:ℝ) - (result a b n y:ℝ) := by
  change (2:ℝ)^n * (coeff a * diff marks offsets n x y z 0 +
    coeff b * diff marks offsets n x y z 1) = _
  unfold result
  rw [Nat.cast_add,Nat.cast_add,reading_value a n _ (bound n x 0).le,
    reading_value b n _ (bound n x 1).le,reading_value a n _ (bound n y 0).le,
    reading_value b n _ (bound n y 1).le,mul_add,mul_left_comm _ (coeff a),
    mul_left_comm _ (coeff b),diff_eval,diff_eval]
  ring

theorem cell (a b : Whole) (n : ℕ) (x : Path Digit) :
    (productLabel (induced marks offsets (form a b).ker) n).atPoint x =
    {y | result a b n y = result a b n x} := by
  ext y
  rw [quotient_cells_iff (fixed _),mem_setOf_eq]
  change (∀ z, diff marks offsets n y x z ∈ (form a b).ker) ↔ _
  constructor
  · intro h
    have e := cost_difference a b n y x 0
    rw [LinearMap.mem_ker.mp (h 0),mul_zero,eq_comm,sub_eq_zero] at e
    exact_mod_cast e
  intro h z
  rw [LinearMap.mem_ker]
  have e := cost_difference a b n y x z
  rw [h,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem entropy_bound (a b : Whole) (n : ℕ) :
    entropyOf source (productLabel (induced marks offsets (form a b).ker) n) ≤
      Real.log (size a b) / Real.log 2 + n := by
  have pos : 0 < size a b := Nat.succ_pos _
  have h : Lists (productLabel (induced marks offsets (form a b).ker) n)
      (trivialCells Digit) (size a b * 2^n) := by
    intro x
    let f := fun z => {y | result a b n y = z}
    refine ⟨(Finset.range (size a b * 2^n)).image f,
      Finset.card_image_le.trans_eq (Finset.card_range _),?_⟩
    intro y _
    rw [cell]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (result_lt a b n y),rfl⟩
  refine (h.price source.law (by positivity) MeasurableSet.univ).trans_eq ?_
  rw [probReal_univ,one_mul,CutOverlaps.bits,one_div,Real.log_inv,neg_neg,
    Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  have nz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [add_div,mul_div_cancel_right₀ _ nz]

theorem rational_le {V : AxisLine} (h : rational V) : value V ≤ 2 := by
  obtain ⟨a,b,h,rfl⟩ := h
  rw [value_eq,rank h,Nat.cast_one]
  have r : R (form a b).ker ≤ 1 := by
    have h0 : Tendsto (fun n : ℕ => (Real.log (size a b)/Real.log 2)/(n:ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := h0.add (tendsto_const_nhds (x:=(1:ℝ)))
    rw [zero_add] at h1
    refine le_of_tendsto_of_tendsto (rate_limit _ source) h1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have e := div_le_div_of_nonneg_right (entropy_bound a b n) (Nat.cast_nonneg n)
    rw [add_div,div_self (by positivity : (n:ℝ) ≠ 0)] at e
    exact e
  linarith only [r]

/-- An integer normal to a nonzero grid displacement gives the line. -/
theorem of_hit {V : AxisLine} (hr : finrank ℝ V = 1) (n : ℕ) {z : E}
    (mem : z ∈ collisions marks offsets n V) (ne : z ≠ 0) : rational V := by
  obtain ⟨x,y,h,w,rfl⟩ := mem
  let z := diff marks offsets n x y w
  let a := (digits n x 1,digits n y 1)
  let b := (digits n y 0,digits n x 0)
  have ha : coeff a = (2:ℝ)^n * z 1 := (diff_eval n x y w 1).symm
  have hb : coeff b = - ((2:ℝ)^n * z 0) := by
    rw [show (2:ℝ)^n * z 0 = _ from diff_eval n x y w 0,neg_sub]
    rfl
  have nz' : form a b ≠ 0 := by
    apply nz
    by_contra! bad
    apply ne
    change z = 0
    have h2 : (2:ℝ)^n ≠ 0 := by positivity
    have z1 := (mul_eq_zero.mp (ha.symm.trans bad.1)).resolve_left h2
    have z0 := (mul_eq_zero.mp (neg_eq_zero.mp (hb.symm.trans bad.2))).resolve_left h2
    ext i
    fin_cases i
    · exact z0
    · exact z1
  have k : z ∈ (form a b).ker := by
    change coeff a * z 0 + coeff b * z 1 = 0
    rw [ha,hb]
    ring
  have strict : ⊥ < V ⊓ (form a b).ker := by
    apply bot_lt_iff_ne_bot.mpr
    intro eq
    have both : z ∈ V ⊓ (form a b).ker := ⟨h w,k⟩
    rw [eq] at both
    exact ne both
  have d := Submodule.finrank_lt_finrank_of_lt strict
  rw [finrank_bot] at d
  have e : V ⊓ (form a b).ker = V := Submodule.eq_of_le_of_finrank_le inf_le_left
    (by rw [hr]; omega)
  exact ⟨a,b,nz',Submodule.eq_of_le_of_finrank_eq
    (e.symm.le.trans inf_le_right) (hr.trans (rank nz').symm)⟩

theorem irrational {V : AxisLine} (hr : finrank ℝ V = 1) (h : ¬rational V) :
    R V = 2 ∧ value V = 3 := by
  have eq : R V = R ⊥ := by
    refine same_rate marks offsets source (fixed V) inv_bot bot_le ?_
    intro n z mem
    by_contra ne
    exact h (of_hit hr n mem ne)
  have bot := base
  rw [value_eq,finrank_bot,Nat.cast_zero,zero_add] at bot
  rw [value_eq,eq,hr,Nat.cast_one,bot]
  norm_num

/-- A concrete infinite sequence of distinct integer directions. -/
def slope (n : ℕ) : AxisLine := (form (1,0) (n,0)).ker

theorem slope_rational (n : ℕ) : rational (slope n) :=
  ⟨_,_,nz (.inl (by norm_num [coeff] : coeff (1,0) ≠ 0)),rfl⟩

theorem slope_injective : Function.Injective slope := by
  intro m n eq
  let x : E := WithLp.toLp 2 (![ -(m:ℝ),1] : Bit → ℝ)
  have h : x ∈ slope m := by
    rw [slope,LinearMap.mem_ker,apply_zero]
    simp [coeff]
  rw [eq,slope,LinearMap.mem_ker,apply_zero] at h
  simp [coeff] at h
  exact_mod_cast (show (m:ℝ) = n by linarith)

theorem transverse {V W : AxisLine} (v : finrank ℝ V = 1)
    (w : finrank ℝ W = 1) (ne : V ≠ W) : 4 ≤ value V + value W := by
  have i : V ⊓ W = ⊥ := by
    by_contra bad
    have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr bad)
    rw [finrank_bot] at h
    have e : V ⊓ W = V := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [v];omega)
    exact ne (Submodule.eq_of_le_of_finrank_eq (e.symm.le.trans inf_le_right) (v.trans w.symm))
  have j : V ⊔ W = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    have e := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [i,finrank_bot,v,w,add_zero] at e
    rw [e,finrank_top]
    simp [Space,Bit]
  have h : value (V ⊓ W) + value (V ⊔ W) ≤ value V + value W :=
    objective_submodular source (by rw [decay];norm_num) (fixed V) (fixed W)
  rw [i,j,base,ceiling] at h
  norm_num at h
  exact h

theorem lower (V : AxisLine) : 2 ≤ value V := by
  by_cases h : V = ⊥
  · rw [h,base]
  by_cases e : V = ⊤
  · rw [e,ceiling]
  have r : finrank ℝ V = 1 := by
    have lo := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
    have hi := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr e)
    rw [finrank_bot] at lo
    rw [finrank_top] at hi
    have size : finrank ℝ (Space Bit) = 2 := by simp [Space,Bit]
    rw [size] at hi
    omega
  obtain ⟨m,ne⟩ : ∃ m, V ≠ slope m := by
    by_contra! bad
    exact Nat.zero_ne_one (slope_injective ((bad 0).symm.trans (bad 1)))
  have rat := slope_rational m
  have d : finrank ℝ (slope m) = 1 := by
    obtain ⟨a,b,u,g⟩ := rat
    rw [g,rank u]
  linarith only [transverse r d ne,rational_le rat]

theorem optimal : IsLeast (scores marks offsets source ⊥) 2 := by
  refine ⟨⟨⊥,le_rfl,inv_bot,base⟩,?_⟩
  rintro _ ⟨V,_,_,rfl⟩
  exact lower V

theorem classification {V : AxisLine} (v : finrank ℝ V = 1) :
    (rational V ∧ R V = 1 ∧ value V = 2) ∨
    (¬rational V ∧ R V = 2 ∧ value V = 3) := by
  by_cases h : rational V
  · have e := le_antisymm (rational_le h) (lower V)
    refine Or.inl ⟨h,?_,e⟩
    rw [value_eq,v,Nat.cast_one] at e
    linarith
  exact Or.inr ⟨h,irrational v h⟩

theorem infinitely_many :
    {V : AxisLine | finrank ℝ V = 1 ∧ IsLeast (scores marks offsets source ⊥) (value V)}.Infinite := by
  refine (infinite_range_of_injective slope_injective).mono ?_
  rintro _ ⟨n,rfl⟩
  have rat := slope_rational n
  rw [mem_setOf_eq,le_antisymm (rational_le rat) (lower _)]
  refine ⟨?_,optimal⟩
  obtain ⟨a,b,u,h⟩ := rat
  rw [h,rank u]

theorem witness {V : AxisLine} (v : finrank ℝ V = 1) :
    rational V ↔ ∃ n, ∃ z ∈ collisions marks offsets n V, z ≠ 0 := by
  constructor
  · intro h
    by_contra! bad
    have r : R V = R ⊥ := by
      refine same_rate marks offsets source (fixed V) inv_bot bot_le ?_
      exact fun n z hz => bad n z hz
    have a := rational_le h
    have b := base
    rw [value_eq,v,Nat.cast_one,r] at a
    rw [value_eq,finrank_bot,Nat.cast_zero,zero_add] at b
    linarith only [a,b]
  rintro ⟨n,z,h,ne⟩
  exact of_hit v n h ne

theorem positive : source.Positive := bernoulli_positive coin (fun a => by rw [mass]; norm_num)

theorem report : Report marks offsets source := by
  exact (general (ρ := fun _ : Digit => (1:ℝ)/2)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source positive offsets).1

def corner (a : Digit) : E := WithLp.toLp 2 (fun j => (a j : ℝ))

theorem corners (a : Digit) : corner a ∈ range (coding marks offsets) := by
  let x : Path Digit := fun _ => a
  let f := Affine.letter (RatioMark.linear marks) offsets
  have h : f a (corner a) = corner a := by
    ext j
    change (a j:ℝ)/2 + 1/2*(a j:ℝ) = (a j:ℝ)
    ring
  have e (n : ℕ) : multiply f n x (corner a) = corner a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change multiply f n x (f a (corner a)) = _
      rw [h,ih]
  refine ⟨x,tendsto_nhds_unique (report.tends x (corner a)) ?_⟩
  exact tendsto_const_nhds.congr fun n => (e n).symm

theorem spanning_grid : affineSpan ℝ (range (coding marks offsets)) = ⊤ := by
  let S := affineSpan ℝ (range (coding marks offsets))
  have mem (a : Digit) : corner a ∈ S := subset_affineSpan ℝ _ (corners a)
  have zero : (0:E) ∈ S := by
    have e : corner (fun _ => 0) = 0 := by
      ext i
      change (((0:Bit):ℕ):ℝ) = 0
      norm_num
    exact e ▸ mem (fun _ => 0)
  have dm (a : Digit) : corner a ∈ S.direction := by
    have p := AffineSubspace.vsub_mem_direction (mem a) zero
    simpa only [vsub_eq_sub,sub_zero] using p
  apply top_unique
  intro z _
  have h : z ∈ S.direction := by
    have e : z = z 0 • corner ![1,0] + z 1 • corner ![0,1] := by
      ext i
      change z i = z 0 * ((![1,0] : Digit) i : ℝ) + z 1 * ((![0,1] : Digit) i : ℝ)
      fin_cases i <;> norm_num [Bit] <;> rfl
    rw [e]
    exact S.direction.add_mem (S.direction.smul_mem _ (dm _)) (S.direction.smul_mem _ (dm _))
  simpa only [vadd_eq_add,add_zero] using AffineSubspace.vadd_mem_of_mem_direction h zero

theorem actual : Ball.Hausdorff (law marks offsets source) 2 ∧
    Recovered source marks offsets ⊥ 2 := by
  have h := spanning_formula (ρ := fun _ : Digit => (1:ℝ)/2)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source positive offsets spanning_grid
  have e : projected marks offsets source ⊥ = 2 := (h.2.2 ⊥ inv_bot).unique optimal
  exact ⟨e ▸ report.whole,from_least source marks offsets report.positive inv_bot optimal⟩

theorem pack_digits {a b u v m : ℕ} (ha : a < m) (hb : b < m)
    (e : a + m * u = b + m * v) : a = b ∧ u = v := by
  have r := congrArg (fun t => t % m) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at r
  rw [r] at e
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel e)⟩

theorem first_window {n m : ℕ} (large : 2^n ≤ m) :
    productLabel (induced marks offsets (slope m)) n =
      productLabel (induced marks offsets ⊥) n := by
  apply Cells.ext
  intro x
  rw [full_cell]
  ext y
  constructor
  · intro h
    rw [slope,cell,mem_setOf_eq] at h
    simp only [result,reading,zero_mul,add_zero,one_mul] at h
    have a := pack_digits ((bound n y 0).trans_le large) ((bound n x 0).trans_le large) h
    apply recover_word
    intro i
    fin_cases i
    · exact a.1
    exact a.2
  intro h
  rw [product_eq]
  exact multiply_depends _ n h

/-- Convergence along each optimal line need not be uniform over the
optimal lines of a fixed system and a fixed source. -/
theorem nonuniform (N : ℕ) :
    ∃ V : AxisLine, finrank ℝ V = 1 ∧ rational V ∧
      value V = 2 ∧ IsLeast (scores marks offsets source ⊥) (value V) ∧
      Tendsto (fun n => trial source marks offsets ⊥ n V) atTop (𝓝 2) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        average marks (trial source marks offsets ⊥ n) V = 3 := by
  let m : ℕ := 2^N
  have rat := slope_rational m
  have dim : finrank ℝ (slope m) = 1 := by
    obtain ⟨a,b,nz',e⟩ := rat
    rw [e,rank nz']
  have v : value (slope m) = 2 := le_antisymm (rational_le rat) (lower _)
  refine ⟨slope m,dim,rat,v,v.symm ▸ optimal,?_,?_⟩
  · rw [←v]
    exact trial_limit source marks offsets ⊥ (fixed _)
  intro n hn le
  have big : 2^n ≤ m := Nat.pow_le_pow_right (by decide) le
  rw [average_fixed _ (fixed _),trial,dim,bill_invariant source marks offsets
    (fixed _),first_window big,base_entropy,decay,finrank_bot]
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : n ≠ 0))]
  norm_num

end Dyadic

end Orient
end CutOverlaps.Dictionary.MetricCode
end
