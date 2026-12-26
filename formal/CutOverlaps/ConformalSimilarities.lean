import CutOverlaps.ConformalCoding
import CutOverlaps.PairCurveBalls
import CutOverlaps.RotationFormula

/-! A Euclidean similarity gives a genuine orthogonal linear operator around any chosen origin, including on the zero space. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

structure Ratios (F : A → E → E) (r : A → ℝ) : Prop where
  pos : ∀ i, 0 < r i
  small : ∀ i, r i < 1
  dist_eq : ∀ i x y, dist (F i x) (F i y) = r i * dist x y

theorem linear_part (G : E → E) (zero : G 0 = 0)
    (same : ∀ x y, dist (G x) (G y) = dist x y) :
    ∃ U : Module.End ℝ E, (∀ x, ‖U x‖ = ‖x‖) ∧ ∀ x, G x = U x := by
  have norm (x : E) : ‖G x‖ = ‖x‖ := by
    simpa only [zero,dist_zero_right] using same x 0
  have dot (x y : E) : ⟪G x,G y⟫ = ⟪x,y⟫ := by
    have t := congrArg (fun v : ℝ => v^2) (same x y)
    simp only [dist_eq_norm,norm_sub_sq_real,norm] at t
    linarith only [t]
  have add (x y : E) : G (x+y) = G x + G y := by
    have h (z : E) : ⟪G (x+y) - (G x + G y), G z⟫ = 0 := by
      rw [inner_sub_left,inner_add_left,dot,dot,dot,inner_add_left,sub_self]
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_right,inner_add_right,h,h,h,add_zero,sub_zero]
  have smul (a : ℝ) (x : E) : G (a • x) = a • G x := by
    have h (z : E) : ⟪G (a • x) - a • G x,G z⟫ = 0 := by
      rw [inner_sub_left,real_inner_smul_left,dot,dot,real_inner_smul_left,sub_self]
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_right,real_inner_smul_right,h,h,mul_zero,sub_zero]
  exact ⟨⟨⟨G,add⟩,smul⟩,norm,fun _ => rfl⟩

theorem Ratios.center (s : Ratios F r) (u : E) (i : A) :
    ∃ U : Module.End ℝ E, (∀ x, ‖U x‖ = ‖x‖) ∧
      ∀ x, F i (u+x) = F i u + r i • U x := by
  let G := fun x => (r i)⁻¹ • (F i (u+x) - F i u)
  have zero : G 0 = 0 := by simp [G]
  have same (x y : E) : dist (G x) (G y) = dist x y := by
    unfold G
    rw [dist_eq_norm,←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (s.pos i)),←dist_eq_norm,s.dist_eq,
      inv_mul_cancel_left₀ (s.pos i).ne',dist_add_left]
  obtain ⟨U,h,e⟩ := linear_part G zero same
  refine ⟨U,h,fun x => ?_⟩
  rw [←e]
  unfold G
  rw [smul_inv_smul₀ (s.pos i).ne',add_sub_cancel]

end Exterior

end CutOverlaps.Lorentz
end

/-! Uniform shrinking and finite-prefix comparisons on a forward-invariant compactum. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}

structure Stable (K : Set E) (F : A → E → E) (r : A → ℝ) : Prop extends Ratios F r where
  compact : IsCompact K
  live : K.Nonempty
  forward : ∀ i, MapsTo (F i) K K

section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def action (F : A → E → E) (i : A) : Function.End E := F i

def run (F : A → E → E) (n : ℕ) (w : Path A) (x : E) :=
  multiply (action F) n w x

theorem run_add (n m : ℕ) (w : Path A) (x : E) :
    run F (n+m) w x = run F n w (run F m (shift n w) x) := by
  unfold run
  rw [multiply_add]
  rfl

theorem run_head (n : ℕ) (w : Path A) (x : E) :
    run F (n+1) w x = F (w 0) (run F n (shift 1 w) x) := by
  rw [Nat.add_comm,run_add,Nat.cast_one]
  rfl

theorem run_succ (n : ℕ) (w : Path A) (x : E) :
    run F (n+1) w x = run F n w (F (w n) x) := by
  unfold run
  rw [multiply]
  rfl

theorem run_agree (n : ℕ) {w v : Path A} (h : ∀ j : ℕ, w j = v j) (x : E) :
    run F n w x = run F n v x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run_succ,run_succ,h,ih]

end

omit [InnerProductSpace ℝ E] in
theorem Ratios.shrink [Fintype A] [Nonempty A] (s : Ratios F r) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n w x y,
      dist (run F n w x) (run F n w y) ≤ c^n * dist x y := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨r i,s.pos i,s.small i,?_⟩
  intro n w x y
  induction n generalizing x y with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    rw [run_succ,run_succ,pow_succ,mul_assoc]
    refine (ih _ _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (s.pos i).le n))
    rw [s.dist_eq]
    exact mul_le_mul_of_nonneg_right (h _ (Finset.mem_univ _)) dist_nonneg

omit [InnerProductSpace ℝ E] in
theorem Stable.run_mem (s : Stable K F r) (n : ℕ) (w : Path A) {x : E} (hx : x ∈ K) :
    run F n w x ∈ K := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => rw [run_succ]; exact ih (s.forward _ hx)

omit [InnerProductSpace ℝ E] in
theorem Ratios.continuous (s : Ratios F r) (i : A) : Continuous (F i) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨r i,(s.pos i).le⟩)
    (fun x y => (s.dist_eq i x y).le)).continuous

end Exterior

end CutOverlaps.Lorentz
end

/-! Use the linear span of all displacements from one actual coded point. This construction also covers a singleton attractor. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {X : Type*} (Y : X → E) (o : X)

def zone := Submodule.span ℝ (range fun w => Y w - Y o)

def radius (w : X) : zone Y o :=
  ⟨Y w - Y o,Submodule.subset_span (mem_range_self w)⟩

theorem radius_zero : radius Y o o = 0 :=
  Subtype.ext (sub_self _)

theorem radius_span : Submodule.span ℝ (range (radius Y o)) = ⊤ := by
  apply Submodule.map_injective_of_injective (zone Y o).subtype_injective
  rw [Submodule.map_span,Submodule.map_subtype_top,←Set.range_comp]
  rfl

abbrev dim := finrank ℝ (zone Y o)
abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable [FiniteDimensional ℝ E]

def basis : zone Y o ≃ₗᵢ[ℝ] Model (dim Y o) := (stdOrthonormalBasis ℝ (zone Y o)).repr
def address := (basis Y o) ∘ radius Y o
def place (x : Model (dim Y o)) := Y o + ((basis Y o).symm x : E)

theorem place_address (w : X) : place Y o (address Y o w) = Y w := by
  rw [place,address,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]
  change Y o + (Y w - Y o) = _
  abel

theorem place_dist (x y : Model (dim Y o)) : dist (place Y o x) (place Y o y) = dist x y := by
  rw [place,place,dist_add_left]
  exact (basis Y o).symm.isometry.dist_eq x y

theorem place_isometry : Isometry (place Y o) := Isometry.of_dist_eq (place_dist Y o)

theorem address_zero : address Y o o = 0 := by
  rw [address,Function.comp_apply,radius_zero,map_zero]

theorem address_span : Submodule.span ℝ (range (address Y o)) = ⊤ := by
  let l := (basis Y o).toLinearEquiv.toLinearMap
  have h := congrArg (Submodule.map l) (radius_span Y o)
  rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr
    (show Function.Surjective l from (basis Y o).surjective)] at h
  rw [address,Set.range_comp]
  exact h

theorem address_full : affineSpan ℝ (range (address Y o)) = ⊤ := by
  let S := affineSpan ℝ (range (address Y o))
  have on (x : X) : address Y o x ∈ S := subset_affineSpan ℝ _ (mem_range_self x)
  have oz : 0 ∈ S := (address_zero Y o) ▸ on o
  have h : ⊤ ≤ S.direction := by
    rw [←address_span Y o]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact (AffineSubspace.mem_direction_iff_eq_vsub_right oz _).mpr
      ⟨_,on x,by rw [vsub_eq_sub,sub_zero]⟩
  refine top_unique fun x _ => ?_
  have t : x +ᵥ (0 : Model (dim Y o)) ∈ S :=
    AffineSubspace.vadd_mem_of_mem_direction (h Submodule.mem_top) oz
  simpa only [vadd_eq_add,add_zero] using t

end Exterior

end CutOverlaps.Lorentz
end

/-! Two-sided path solutions exist on any compact trap. Every such solution is uniquely determined by the future. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}
omit [InnerProductSpace ℝ E]

structure Coded (K : Set E) (F : A → E → E) (Y : Path A → E) : Prop where
  mem : ∀ w, Y w ∈ K
  step : ∀ w, Y w = F (w 0) (Y (shift 1 w))

omit [NormedAddCommGroup E] in
theorem Coded.iterate (t : Coded K F Y) (n : ℕ) (w : Path A) :
    Y w = run F n w (Y (shift n w)) := by
  induction n with
  | zero =>
    have h : shift (0:ℤ) w = w := by ext; simp [shift]
    rw [Nat.cast_zero,h]
    rfl
  | succ n ih =>
    have head := t.step (shift n w)
    have tail : shift 1 (shift n w) = shift ↑(n+1) w := by
      ext i
      simp only [shift,Nat.cast_add,Nat.cast_one]
      congr 1
      omega
    rw [tail,show shift n w 0 = w n by simp [shift]] at head
    rw [run_succ,←head]
    exact ih

variable [Fintype A] [Nonempty A]

theorem Stable.bound (s : Stable K F r) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n w, ∀ x ∈ K, ∀ y ∈ K,
      dist (run F n w x) (run F n w y) ≤ b n := by
  obtain ⟨c,pos,small,shrink⟩ := s.shrink
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp s.compact.isBounded
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small).mul_const D
  rw [zero_mul] at lim
  exact ⟨_,lim,fun n w x hx y hy => (shrink n w x y).trans
    (mul_le_mul_of_nonneg_left (hD hx hy) (pow_nonneg pos.le n))⟩

theorem Stable.tends (s : Stable K F r) (t : Coded K F Y) (w : Path A) {x : E} (hx : x ∈ K) :
    Tendsto (fun n => run F n w x) atTop (𝓝 (Y w)) := by
  obtain ⟨b,lim,hb⟩ := s.bound
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [t.iterate n w]
  exact hb n w x hx _ (t.mem _)

theorem Stable.agree (s : Stable K F r) (t : Coded K F Y) {w v : Path A}
    (eq : ∀ j : ℕ, w j = v j) : Y w = Y v := by
  obtain ⟨x,hx⟩ := s.live
  exact tendsto_nhds_unique ((s.tends t w hx).congr' (Eventually.of_forall
    fun n => run_agree n eq x)) (s.tends t v hx)

theorem Stable.invariant (s : Stable K F r) (t : Coded K F Y) (i : A) :
    MapsTo (F i) (range Y) (range Y) := by
  rintro _ ⟨w,rfl⟩
  let v : Path A := fun j => if j = 0 then i else w (j-1)
  have eq : ∀ j : ℕ, shift 1 v j = w j := by
    intro j
    change v (j+1) = _
    rw [show v (j+1) = w (↑j+1-1) from if_neg (by omega),add_sub_cancel_right]
  exact ⟨v,by rw [t.step v,s.agree t eq]; simp [v]⟩

theorem Stable.coded [CompleteSpace E] (s : Stable K F r) :
    ∃ Y, Coded K F Y := by
  obtain ⟨b,lim,hb⟩ := s.bound
  obtain ⟨x,hx⟩ := s.live
  let Y := fun w => limUnder atTop (fun n => run F n w x)
  have tends (w : Path A) : Tendsto (fun n => run F n w x) atTop (𝓝 (Y w)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_tendsto_0' b ?_ lim
    intro n m h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    exact hb n w x hx _ (s.run_mem _ _ hx)
  refine ⟨Y,fun w => s.compact.isClosed.mem_of_tendsto (tends w)
    (Eventually.of_forall fun n => s.run_mem n w hx),fun w => ?_⟩
  have head := ((s.continuous (w 0)).tendsto _).comp (tends (shift 1 w))
  exact tendsto_nhds_unique (((tends w).comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun n => run_head n w x)) head

end Exterior

end CutOverlaps.Lorentz
end

/-! The orthogonal part preserves the actual displacement span by linearity. Restricting here matters for prefix codes that lose directions. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {X : Type*} (Y : X → E) (o : X)

theorem sub_mem_zone {x y : E} (hx : x ∈ range Y) (hy : y ∈ range Y) :
    x - y ∈ zone Y o := by
  obtain ⟨w,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [←sub_sub_sub_cancel_right (Y w) (Y v) (Y o)]
  exact (zone Y o).sub_mem (radius Y o w).property (radius Y o v).property

theorem Ratios.preserves (s : Ratios F r) (i : A) (fw : MapsTo (F i) (range Y) (range Y))
    (U : Module.End ℝ E) (act : ∀ x, F i (Y o + x) = F i (Y o) + r i • U x) :
    ∀ x ∈ zone Y o, U x ∈ zone Y o := by
  change zone Y o ≤ (zone Y o).comap U
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w,rfl⟩
  change U (Y w - Y o) ∈ zone Y o
  apply ((zone Y o).smul_mem_iff (s.pos i).ne').mp
  have eq := act (Y w - Y o)
  rw [add_sub_cancel] at eq
  have same : r i • U (Y w - Y o) = F i (Y w) - F i (Y o) := by
    rw [eq]
    abel
  rw [same]
  exact sub_mem_zone Y o (fw (mem_range_self w)) (fw (mem_range_self o))

variable [FiniteDimensional ℝ E]

theorem Ratios.recenter (s : Ratios F r) (i : A) (fw : MapsTo (F i) (range Y) (range Y)) :
    ∃ (U : Module.End ℝ (Model (dim Y o))) (b : Model (dim Y o)),
      (∀ z, ‖U z‖ = ‖z‖) ∧ ∀ z, F i (place Y o z) = place Y o (b + r i • U z) := by
  obtain ⟨U,h,act⟩ := s.center (Y o) i
  let V := U.restrict (s.preserves Y o i fw U act)
  let e := basis Y o
  let T := e.toLinearEquiv.toLinearMap.comp (V.comp e.symm.toLinearEquiv.toLinearMap)
  let b : zone Y o := ⟨F i (Y o) - Y o,sub_mem_zone Y o
    (fw (mem_range_self o)) (mem_range_self o)⟩
  refine ⟨T,e b,fun z => ?_,fun z => ?_⟩
  · change ‖e (V (e.symm z))‖ = ‖z‖
    rw [e.norm_map]
    change ‖U (e.symm z : E)‖ = _
    rw [h]
    exact e.symm.norm_map z
  · change F i (Y o + (e.symm z : E)) =
      Y o + (e.symm (e b + r i • e (V (e.symm z))) : E)
    rw [map_add,map_smul,e.symm_apply_apply,e.symm_apply_apply,Submodule.coe_add,
      Submodule.coe_smul_of_tower,←add_assoc,act]
    change _ = Y o + (F i (Y o) - Y o) + r i • U (e.symm z : E)
    rw [add_sub_cancel]

end Exterior

end CutOverlaps.Lorentz
end

/-! Represent the actual system on its own displacement span, with the given ratios and orthonormal coordinates. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}
variable [FiniteDimensional ℝ E]
open Dictionary Dictionary.MetricCode

structure Stage (F : A → E → E) (r : A → ℝ) (Y : Path A → E) where
  o : Path A
  U : A → Module.End ℝ (Model (dim Y o))
  b : A → Model (dim Y o)
  pos : ∀ i, 0 < r i
  small : ∀ i, r i < 1
  iso : ∀ i z, ‖U i z‖ = ‖z‖
  commute : ∀ i z, F i (place Y o z) = place Y o (b i + r i • U i z)

def Stable.stage [Fintype A] [Nonempty A] (s : Stable K F r) (t : Coded K F Y)
    (o : Path A) : Stage F r Y :=
  let e := fun i => s.recenter Y o i (s.invariant t i)
  ⟨o,fun i => (e i).choose,fun i => (e i).choose_spec.choose,
    s.pos,s.small,fun i => (e i).choose_spec.choose_spec.1,
    fun i => (e i).choose_spec.choose_spec.2⟩

namespace Stage
variable (z : Stage F r Y)

abbrev marks := RatioMark.maps r z.U z.pos z.small z.iso
abbrev letters := Affine.letter (RatioMark.linear z.marks) z.b

theorem conjugate (n : ℕ) (w : Path A) (x : Model (dim Y z.o)) :
    run F n w (place Y z.o x) = place Y z.o (multiply z.letters n w x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,z.commute,ih,multiply]
    rfl

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem coding_eq (s : Stable K F r) (t : Coded K F Y) {p : Process A} (hp : p.Positive) :
    coding z.marks z.b = address Y z.o := by
  have R : Report z.marks z.b p := report p hp z.small
  funext w
  apply (place_isometry Y z.o).injective
  rw [place_address]
  have h := (place_isometry Y z.o).continuous.tendsto _ |>.comp
    (R.tends w (address Y z.o z.o))
  apply tendsto_nhds_unique h
  refine (s.tends t w (t.mem z.o)).congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply,←z.conjugate,place_address]

end Stage
end Exterior

end CutOverlaps.Lorentz
end

/-! The group test in §1.4.4. We take the pointwise closure of the generated orthogonal group; the invariant planes are exactly those tested by the individual letters. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}
variable [FiniteDimensional ℝ E]
open Dictionary Dictionary.MetricCode

open Dictionary.Past.Quotient
namespace Stage
variable (z : Stage F r Y)

abbrev Index (z : Stage F r Y) := Fin (dim Y z.o)

def rotation (i : A) : Rotation z.Index := (z.marks i).unitaryPart

theorem rotation_eq (i : A) (x : Model (dim Y z.o)) : z.rotation i x = z.U i x := by
  have eq : r i • z.U i x = r i • z.rotation i x := RatioMark.act_unitary (z.marks i) x
  have e := congrArg (fun y => (r i)⁻¹ • y) eq
  simpa only [inv_smul_smul₀ (z.pos i).ne'] using e.symm

theorem onto (i : A) : Function.Surjective (z.U i) := by
  intro x
  obtain ⟨y,hy⟩ := (z.rotation i).surjective x
  exact ⟨y,(z.rotation_eq i y).symm.trans hy⟩

def generated : Subgroup (Rotation z.Index) := Subgroup.closure (range z.rotation)

def group : Set (Model (dim Y z.o) → Model (dim Y z.o)) :=
  closure ((fun R : Rotation z.Index => ⇑R) '' (z.generated : Set (Rotation z.Index)))

def fixed (V : Plane z.Index) : Prop :=
  ∀ R ∈ z.group, MapsTo R (V : Set _) (V : Set _)

theorem fixed_iff (V : Plane z.Index) : z.fixed V ↔ invariant z.marks V := by
  constructor
  · intro h i x hx
    have mem : z.rotation i ∈ z.generated := Subgroup.subset_closure (mem_range_self i)
    exact h _ (subset_closure ⟨z.rotation i,mem,rfl⟩) hx
  intro h
  let H : Subgroup (Rotation z.Index) :=
    { carrier := {R | ∀ x ∈ V, R x ∈ V}
      one_mem' := fun _ hx => hx
      mul_mem' := fun ha hb x hx => ha _ (hb x hx)
      inv_mem' := fun {R} hR => reverse_inclusion V R hR }
  have bound : z.generated ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  intro R hR x hx
  have closed : IsClosed ((fun M : Model (dim Y z.o) → Model (dim Y z.o) => M x) ⁻¹'
      (V : Set _)) := V.closed_of_finiteDimensional.preimage (continuous_apply x)
  apply closure_minimal _ closed hR
  rintro _ ⟨T,hT,rfl⟩
  exact (show ∀ y ∈ V, T y ∈ V from bound hT) x hx

end Stage
end Exterior

end CutOverlaps.Lorentz
end

/-! The minimum over closed-group invariant subspaces observes the full induced product on every quotient. Zero-dimensional spans require no exception in the proof. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}
variable [FiniteDimensional ℝ E]
open Dictionary Dictionary.MetricCode

open Dictionary.Past.Quotient
namespace Stage
variable (z : Stage F r Y)

abbrev productOn (V : Plane z.Index) := induced z.marks z.b V

theorem on_cosets {V : Plane z.Index} (h : z.fixed V) (n : ℕ) (w : Path A)
    (x : Model (dim Y z.o)) :
    multiply (z.productOn V) n w (V.mkQ x) = V.mkQ (multiply z.letters n w x) :=
  induced_product ((z.fixed_iff V).mp h) n w x

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (p : Process A)

def alternatives : Set ℝ :=
  {d | ∃ V : Plane z.Index, z.fixed V ∧
    (finrank ℝ V : ℝ) + rateOf (z.productOn V) p / Similarity.exponent p r = d}

structure Minimum (D : ℝ) : Prop where
  positive : 0 < Similarity.exponent p r
  least : IsLeast (z.alternatives p) D
  rates : ∀ V : Plane z.Index, z.fixed V →
    Tendsto (fun n : ℕ => entropyOf p (productLabel (z.productOn V) n) / n)
      atTop (𝓝 (rateOf (z.productOn V) p))

variable {z p} {D : ℝ}

theorem Minimum.nonneg (m : z.Minimum p D) : 0 ≤ D := by
  obtain ⟨V,hV,rfl⟩ := m.least.1
  have h : 0 ≤ rateOf (z.productOn V) p := by
    apply ge_of_tendsto' (m.rates V hV)
    exact fun n => div_nonneg (Cells.entropy_nonneg p.law MeasurableSet.univ _ _) (by positivity)
  exact add_nonneg (Nat.cast_nonneg _) (div_nonneg h m.positive.le)

theorem Minimum.upper (m : z.Minimum p D) : D ≤ dim Y z.o := by
  apply m.least.2
  refine ⟨⊤,(z.fixed_iff ⊤).mpr inv_top,?_⟩
  rw [productOn,top_rate,zero_div,add_zero,finrank_top]
  exact congrArg Nat.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dim Y z.o))

theorem Minimum.zero (m : z.Minimum p D) (h : dim Y z.o = 0) : D = 0 := by
  exact le_antisymm (by simpa only [h,Nat.cast_zero] using m.upper) m.nonneg

theorem minimum_of_ordinary (R : Report z.marks z.b p) (a : ordinary z.marks z.b p) :
    z.Minimum p (projected z.marks z.b p ⊥) := by
  refine ⟨R.positive,?_,fun V hV => R.rates V ((z.fixed_iff V).mp hV)⟩
  unfold alternatives
  simp only [z.fixed_iff]
  exact a.ambient p

end Stage
end Exterior

end CutOverlaps.Lorentz
end

/-! Apply the ordinary formula on the true affine span and move the resulting exact dimension back to the ambient space. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}
variable [FiniteDimensional ℝ E]
open Dictionary Dictionary.MetricCode

open Dictionary.Past.Quotient
namespace Stage
variable (z : Stage F r Y)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

variable [MeasurableSpace E] [BorelSpace E]
variable (s : Stable K F r) (t : Coded K F Y) (p : Process A) (hp : p.Positive)

def value := projected z.marks z.b p ⊥

include s t hp in
theorem stationary :
    Measurable Y ∧ z.Minimum p (z.value p) ∧ Ball.Hausdorff (p.law.map Y) (z.value p) := by
  have h := z.coding_eq s t hp
  have span : affineSpan ℝ (range (coding z.marks z.b)) = ⊤ := h.symm ▸ address_full Y z.o
  obtain ⟨R,_,a⟩ := spanning_formula z.pos z.small z.iso p hp z.b span
  have m : z.Minimum p (z.value p) := minimum_of_ordinary R a
  have eq (w : Path A) : place Y z.o (coding z.marks z.b w) = Y w := by
    rw [h,place_address]
  have rest : Y = place Y z.o ∘ coding z.marks z.b := funext fun w => (eq w).symm
  have meas : Measurable Y := rest ▸
    (place_isometry Y z.o).continuous.measurable.comp R.measurable
  refine ⟨meas,m,Curve.transport R.measurable meas zero_lt_one ?_ ?_ m.nonneg
    R.whole.pointwise⟩
  · intro x y
    rw [←eq y,←eq x,place_dist,one_mul]
  · intro x y
    rw [←eq y,←eq x,place_dist,one_mul]

end Stage
end Exterior

end CutOverlaps.Lorentz
end
