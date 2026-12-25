import CutOverlaps.FactorEntropy
import CutOverlaps.RotationAnnulus

/-! For V ≤ F the fixed directions are the orthogonal complement
of F. Use the original ambient space to avoid any additional
choice of basis for the fixed coordinates. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}

def moving (V F : Plane K) : Space K →ₗ[ℝ] (K → ℝ) where
  toFun x i := perpendicular V x i - perpendicular F x i
  map_add' x y := by
    funext i
    simp only [map_add,PiLp.add_apply,Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    simp only [map_smul,PiLp.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def axis (s : A → RatioMark K) (F : Plane K) :=
  Similarity.parts (fun a => (s a).ratio) (visible s F)

theorem axis_apply (v : invariant s F) (a : A) (x : Space K) :
    axis s F a (perpendicular F x) = perpendicular F ((s a).act x) := by
  have same := perpendicular_left (show F ≤ F from le_rfl) x
  have kill := split_plane F (perpendicular F x)
  rw [same,add_eq_left] at kill
  change (s a).ratio • visible s F a (perpendicular F x) = _
  rw [visible_apply,same,kill,add_zero,linear_map v,RatioMark.act_unitary]

theorem axis_action (v : invariant s F) (n : ℕ) (z : Path A) (x : Space K) :
    multiply (axis s F) n z (perpendicular F x) =
      perpendicular F (multiply (RatioMark.linear s) n z x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change multiply (axis s F) n z (axis s F (z n) (perpendicular F x)) = _
    rw [axis_apply v,ih]
    rfl

theorem projected (v : invariant s F) (n : ℕ) (z : Path A) :
    Affine.point (axis s F) (offsets c F) n z = perpendicular F (Natural.B s c n z) := by
  have eq (m : ℕ) (x : Space K) :
      multiply (Affine.letter (axis s F) (offsets c F)) m z (perpendicular F x) =
        perpendicular F (multiply (Affine.letter (RatioMark.linear s) c) m z x) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      change multiply (Affine.letter (axis s F) (offsets c F)) m z
        (perpendicular F (c (z m)) + axis s F (z m) (perpendicular F x)) = _
      rw [axis_apply v,←map_add,ih]
      rfl
  have e := eq n 0
  rw [map_zero] at e
  exact e


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! The fixed projection uses block factors and one total
multiplicity vector. Knowing the final scalar suffices even when
the individual block ratios are not supplied. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

variable {b t : ℕ} {x y : Path A}

def ledger (s : A → RatioMark K) (F : Plane K) (b t : ℕ) :=
  (Affine.record (axis s F) b t).pair (Similarity.counts A (t*b))

theorem word_ledger (s : A → RatioMark K) (F : Plane K) (b t : ℕ) :
    (words A (t*b)).refines (ledger s F b t) := by
  intro z u hu
  have eq : block 0 (t*b) u = block 0 (t*b) z := hu
  refine ⟨congrArg (Affine.factors (axis s F) b t) eq,?_⟩
  rw [Similarity.counts_at]
  exact Similarity.tally_depends _ eq

theorem ratio (h : y ∈ (ledger s F b t).atPoint x) :
    (multiply s (t*b) y).ratio = (multiply s (t*b) x).ratio := by
  have tag := h.2
  rw [Similarity.counts_at] at tag
  have e : Similarity.tally (t*b) y = Similarity.tally (t*b) x := tag
  let f := fun a => (s a).ratio
  rw [RatioMark.ratio_word,RatioMark.ratio_word,Similarity.scalars f,
    Similarity.scalars f,e]

theorem factors (h : y ∈ (ledger s F b t).atPoint x) :
    Affine.factors (axis s F) b t (block 0 (t*b) y) =
      Affine.factors (axis s F) b t (block 0 (t*b) x) := h.1

theorem axis_eq (h : y ∈ (ledger s F b t).atPoint x) :
    multiply (axis s F) (t*b) y = multiply (axis s F) (t*b) x := by
  have e := Affine.preceding (axis s F) (factors h) t le_rfl
  rwa [multiply_depends _ _ (read_extend _),multiply_depends _ _ (read_extend _)] at e

theorem fixed_action (v : invariant s F) (h : y ∈ (ledger s F b t).atPoint x)
    (z : Space K) :
    perpendicular F (multiply (RatioMark.linear s) (t*b) y z) =
      perpendicular F (multiply (RatioMark.linear s) (t*b) x z) := by
  rw [←axis_action v,←axis_action v,axis_eq h]


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Each conditioned fixed translation is a subset sum in a
single linear-size list. This supplies the actual dictionary in
the fixed-cost theorem. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}

def coords : Space K →ₗ[ℝ] (K → ℝ) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def displacement (s : A → RatioMark K) (c : A → Space K) (n : ℕ) (x : Path A) :=
  (multiply s n x).ratio⁻¹ • Natural.B s c n x

def fixed (s : A → RatioMark K) (c : A → Space K) (F : Plane K)
    (n : ℕ) (j : K) (x : Path A) := perpendicular F (displacement s c n x) j

theorem values (v : invariant s F) (n : ℕ) (x : Path A) :
    (fun j => fixed s c F n j x) =
      coords ((multiply s n x).ratio⁻¹ • Affine.point (axis s F) (offsets c F) n x) := by
  rw [projected v]
  funext j
  rw [fixed,displacement,map_smul]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem fixed_known (n : ℕ) (j : K) : (words A n).Known (fixed s c F n j) := by
  intro x y hy
  have e : block 0 n y = block 0 n x := hy
  rw [fixed,fixed,displacement,displacement,multiply_depends _ _ e,Natural.same_translation e]

theorem list (v : invariant s F) {b t : ℕ} {R : Cells (Path A)}
    (given : R.refines (ledger s F b t)) :
    Copies.coded R (fixed s c F (t*b)) (Fin t × Word A b) := by
  intro D hd
  obtain ⟨x,rfl⟩ := R.represented hd
  let g := Affine.vectors (axis s F) (offsets c F) b t (block 0 (t*b) x)
  refine ⟨fun i => coords ((multiply s (t*b) x).ratio⁻¹ • g i),?_⟩
  intro y hy
  obtain ⟨S,eq⟩ := Affine.representation (axis s F) (offsets c F) (factors (given x hy))
  unfold Affine.point at eq
  rw [multiply_depends _ _ (read_extend _)] at eq
  refine ⟨S,?_⟩
  rw [values v,ratio (given x hy),Affine.point,eq,Finset.smul_sum,map_sum]

theorem dictionary (v : invariant s F) {b t : ℕ} {R : Cells (Path A)}
    (given : R.refines (ledger s F b t)) (positive : 0 < b) :
    ∃ N : ℕ, (N:ℝ) ≤ (Fintype.card A:ℝ)^b * ((t*b:ℕ):ℝ) ∧
      Copies.coded R (fixed s c F (t*b)) (Fin N) :=
  ⟨_,Affine.size A b t positive,Annulus.enumerate (list v given)⟩


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Recover the genuine quotient map from the given ledger,
moving readout and fixed translation. Only the two invariant
subspaces and their projections enter the proof. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}

theorem join {x y : Space K} (a : moving V F y = moving V F x)
    (b : perpendicular F y = perpendicular F x) :
    perpendicular V y = perpendicular V x := by
  apply PiLp.ext
  intro j
  have eq : perpendicular V y j - perpendicular F y j =
      perpendicular V x j - perpendicular F x j := congrFun a j
  rw [b] at eq
  linarith only [eq]

theorem basis {u v : RatioMark K}
    (h : ∀ j : K, moving V F (u.unitaryPart (EuclideanSpace.single j 1)) =
      moving V F (v.unitaryPart (EuclideanSpace.single j 1))) (z : Space K) :
    moving V F (u.unitaryPart z) = moving V F (v.unitaryPart z) := by
  let q := EuclideanSpace.basisFun K ℝ
  have eq (j : K) : moving V F (u.unitaryPart (q j)) = moving V F (v.unitaryPart (q j)) := by
    unfold q
    rw [EuclideanSpace.basisFun_apply]
    exact h j
  rw [←q.sum_repr z]
  simp only [map_sum,map_smul,eq]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem decode (v : invariant s V) (f : invariant s F) {b t : ℕ} {R : Cells (Path A)}
    (given : R.refines (ledger s F b t)) (x y : Path A) (hy : y ∈ R.atPoint x)
    (left : ∀ j, Mesh.readings s c (moving V F) (t*b) j y =
      Mesh.readings s c (moving V F) (t*b) j x)
    (right : ∀ j, fixed s c F (t*b) j y = fixed s c F (t*b) j x) :
    y ∈ (productLabel (induced s c V) (t*b)).atPoint x := by
  have label := given x hy
  have same := ratio label
  have norm : perpendicular V (displacement s c (t*b) y) =
      perpendicular V (displacement s c (t*b) x) :=
    join (F := F) (funext fun j => left (j,none)) (PiLp.ext right)
  rw [displacement,displacement,map_smul,map_smul,same] at norm
  have trans := (smul_right_injective (Space K)
    (inv_ne_zero (multiply s (t*b) x).pos.ne')) norm
  rw [product_eq,quotient_eq v]
  intro z
  rw [Affine.action,Affine.action,map_add,map_add]
  apply congrArg₂ (· + ·) trans
  refine join (F := F) ?_ (fixed_action f label z)
  rw [←RatioMark.act_word,←RatioMark.act_word,RatioMark.act_unitary,
    RatioMark.act_unitary,map_smul,map_smul,same]
  exact congrArg ((multiply s (t*b) x).ratio • ·) (basis (u := multiply s (t*b) y) (v := multiply s (t*b) x) (V := V) (F := F) (fun j => funext fun i => left (i,some j)) z)


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! The natural translation cell and the exact total ratio give a
uniform bound for the normalized translation discrepancy. No
lower bound for the ratio is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}

theorem cell_bound {r q : RatioMark K} {x y : Space K} (same : r.ratio = q.ratio)
    (cell : Natural.localCell r x = Natural.localCell q y) :
    dist (r.ratio⁻¹ • x) (q.ratio⁻¹ • y) ≤ 2*extent K := by
  have eq : Natural.depth r = Natural.depth q := (Prod.mk.inj cell).1
  have grid := (Prod.mk.inj cell).2
  rw [eq] at grid
  have small : (2:ℝ)^Natural.depth q * dist x y ≤ extent K :=
    (Natural.grid K).small _ _ _ grid
  have lo := Natural.lower q
  rw [pow_succ] at lo
  rw [same,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr q.pos).le]
  have inv : q.ratio⁻¹ ≤ 2^Natural.depth q * 2 := by
    apply le_of_mul_le_mul_right _ q.pos
    rwa [inv_mul_cancel₀ q.pos.ne']
  exact (mul_le_mul_of_nonneg_right inv dist_nonneg).trans (by linarith only [small])

theorem proj_norm (V : Plane K) (x : Space K) : ‖perpendicular V x‖ ≤ ‖x‖ := by
  exact ((perpendicular V).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (projection_size V))

theorem bounded (V : Plane K) (x y : Space K) (j : K) :
    |perpendicular V x j - perpendicular V y j| ≤ dist x y := by
  rw [←Real.dist_eq]
  refine (PiLp.dist_apply_le (perpendicular V x) (perpendicular V y) j).trans ?_
  have proj := proj_norm V (x-y)
  rw [map_sub,←dist_eq_norm,←dist_eq_norm] at proj
  exact proj

theorem projected_bound (sub : V ≤ F) (x y : Space K) (j : K) :
    |perpendicular F x j - perpendicular F y j| ≤ dist (perpendicular V x) (perpendicular V y) := by
  have le := bounded F (perpendicular V x) (perpendicular V y) j
  rwa [perpendicular_right sub,perpendicular_right sub] at le

theorem moving_bound (sub : V ≤ F) (x y : Space K) (j : K) :
    |moving V F x j - moving V F y j| ≤ 2 * dist (perpendicular V x) (perpendicular V y) := by
  have h := PiLp.dist_apply_le (perpendicular V x) (perpendicular V y) j
  rw [Real.dist_eq] at h
  change |(perpendicular V x j - perpendicular F x j) -
    (perpendicular V y j - perpendicular F y j)| ≤ _
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add h (projected_bound sub x y j))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem coarse_distance (v : invariant s V) {n : ℕ} {x y : Path A}
    (same : (multiply s n y).ratio = (multiply s n x).ratio)
    (cell : y ∈ (Natural.word s (offsets c V) n).atPoint x) :
    dist (perpendicular V (displacement s c n y)) (perpendicular V (displacement s c n x)) ≤
      2 * extent K := by
  have eq := (Natural.word_at _ _ _ _ _).mp cell
  simp only [displacement,map_smul,Natural.B,Affine.point,affine_prefix v,map_zero]
  exact cell_bound same eq


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! A coarse refinement to a prescribed precision. Each step
uses a bounded number of labels, independent of the word length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω)
    [IsFiniteMeasure μ] {W P : Cells Ω} {X : J → Ω → ℝ}

def perStep (J : Type*) [Fintype J] := |bits (1 / breadth J)|

theorem refine_one (small : μ.real univ ≤ 1) (known : ∀ j, W.Known (X j))
    (word : W.refines P) {i : ℕ} (box : fine X P i) :
    ∃ Q, W.refines Q ∧ Q.refines P ∧ fine X Q (i+1) ∧
      entropy μ univ Q P ≤ perStep J := by
  have charge : controlled X P i (fun _ => 1) := by
    intro x y hy j
    exact (Real.sqrt_le_one.mpr (box x y hy j)).trans (by norm_num)
  obtain ⟨Q,K,h⟩ := refine_level μ X known word (fun _ => zero_le_one)
    (integrable_const 1) box charge
  refine ⟨Q,h.read,h.nest,h.next,?_⟩
  refine (h.width.price μ (show 0 < breadth J from Fintype.card_pos) MeasurableSet.univ).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) measureReal_nonneg).trans
    (mul_le_of_le_one_left (abs_nonneg _) small)

theorem refine_many (small : μ.real univ ≤ 1) (known : ∀ j, W.Known (X j))
    (word : W.refines P) (box : fine X P 0) (n : ℕ) :
    ∃ Q, W.refines Q ∧ Q.refines P ∧ fine X Q n ∧
      entropy μ univ Q P ≤ n * perStep J := by
  induction n with
  | zero =>
    have self : P.refines P := fun _ => Subset.rfl
    refine ⟨P,word,self,box,?_⟩
    simp only [entropy,score,absorbed self,sub_self,integral_zero,Nat.cast_zero,zero_mul,le_rfl]
  | succ n ih =>
    obtain ⟨Q,read,prev,size,price⟩ := ih
    obtain ⟨T,r,sub,h,le⟩ := refine_one μ small known read size
    refine ⟨T,r,sub.trans prev,h,?_⟩
    have e := slice_chain μ MeasurableSet.univ Q T P
    rw [Cells.pair_comm Q T,absorbed sub,Cells.pair_comm P Q,absorbed prev] at e
    rw [e,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add price le


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! All columns, including the orthogonal parts, have a common
dimension-dependent radius on each initial cell. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}

theorem exists_bound (K : Type*) [Fintype K] :
    ∃ d : ℕ, 4*extent K+4 ≤ (4:ℝ)^d :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).eventually
    (eventually_ge_atTop (4*extent K+4))).exists

def reserve (K : Type*) [Fintype K] := Nat.find (exists_bound K)

theorem enough_room (K : Type*) [Fintype K] : 4*extent K+4 ≤ (4:ℝ)^reserve K :=
  Nat.find_spec (exists_bound K)

theorem unit (r : RatioMark K) (j : K) :
    ‖r.unitaryPart (EuclideanSpace.single j 1)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact (PiLp.norm_single 2 (fun _ : K => ℝ) j (1:ℝ)).trans norm_one

theorem rotation_distance (V : Plane K) (r q : RatioMark K) (j : K) :
    dist (perpendicular V (r.unitaryPart (EuclideanSpace.single j 1)))
      (perpendicular V (q.unitaryPart (EuclideanSpace.single j 1))) ≤ 2 := by
  rw [dist_eq_norm,←map_sub]
  refine (proj_norm V _).trans ((norm_sub_le _ _).trans ?_)
  rw [unit,unit]
  norm_num

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem boxes (v : invariant s V) (sub : V ≤ F) {b t : ℕ} {R : Cells (Path A)}
    (tag : R.refines (ledger s F b t))
    (grid : R.refines (Natural.word s (offsets c V) (t*b)))
    (x y : Path A) (hy : y ∈ R.atPoint x) :
    (∀ j, |Mesh.readings s c (moving V F) (t*b) j y -
      Mesh.readings s c (moving V F) (t*b) j x| ≤ 4^reserve K) ∧
    (∀ j, |fixed s c F (t*b) j y - fixed s c F (t*b) j x| ≤ 4^reserve K) := by
  have d := coarse_distance v (ratio (tag x hy)) (grid x hy)
  have room := enough_room K
  have nn := extent_nn K
  constructor
  · rintro ⟨j,_|a⟩
    · exact (moving_bound sub (displacement s c (t*b) y) (displacement s c (t*b) x) j).trans
        (by linarith only [d,room])
    exact (moving_bound sub
        ((multiply s (t*b) y).unitaryPart (EuclideanSpace.single a 1))
        ((multiply s (t*b) x).unitaryPart (EuclideanSpace.single a 1)) j).trans
      (by linarith only [rotation_distance V (multiply s (t*b) y) (multiply s (t*b) x) a,nn,room])
  intro j
  exact (projected_bound sub (displacement s c (t*b) y) (displacement s c (t*b) x) j).trans
    (by linarith only [d,room,nn])


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Begin at any uniform diameter bound 4^a. After a+o
refinements the desired precision 4^{-o} has been reached. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

open Mesh
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω)
    [IsFiniteMeasure μ] {W P : Cells Ω} {X : J → Ω → ℝ}

def radius (X : J → Ω → ℝ) (P : Cells Ω) (a : ℕ) :=
  ∀ x, ∀ y ∈ P.atPoint x, ∀ j, |X j y - X j x| ≤ 4^a

theorem sharpen (small : μ.real univ ≤ 1) (known : ∀ j, W.Known (X j))
    (word : W.refines P) {a : ℕ} (box : radius X P a) (o : ℕ) :
    ∃ Q, W.refines Q ∧ Q.refines P ∧ fine X Q o ∧
      entropy μ univ Q P ≤ ((a+o:ℕ):ℝ) * perStep J := by
  let Y (j : J) (x : Ω) := X j x / 4^a
  have read (j) : W.Known (Y j) := (known j).comp (· / 4^a)
  have pos : 0 < (4:ℝ)^a := by positivity
  have diff (j x y) : |Y j x - Y j y| = |X j y - X j x| / 4^a := by
    unfold Y
    rw [abs_sub_comm,←sub_div,abs_div,abs_of_pos pos]
  have size : fine Y P 0 := by
    intro x y hy j
    rw [pow_zero,one_mul,diff,div_le_one pos]
    exact box x y hy j
  obtain ⟨Q,byWord,sub,fit,cost⟩ := refine_many μ small read word size (a+o)
  refine ⟨Q,byWord,sub,?_,cost⟩
  intro x y hy j
  have bound := fit x y hy j
  rw [diff,pow_add,mul_comm ((4:ℝ)^a),mul_assoc,mul_div_cancel₀ _ pos.ne',
    abs_sub_comm] at bound
  exact bound


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Sharpen both projected coordinate families on every initial
label. The initial entropy charge is linear in the requested mesh
precision, with a coefficient depending only on dimension. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def multiplier (K : Type*) [Fintype K] := perStep (K × Option K) + perStep K

def refinementCost (K : Type*) [Fintype K] (o : ℕ) :=
  ((reserve K + o:ℕ):ℝ) * multiplier K

theorem refine (μ : Measure (Path A)) [IsFiniteMeasure μ] (small : μ.real univ ≤ 1)
    (v : invariant s V) (sub : V ≤ F) {b t : ℕ} {R : Cells (Path A)}
    (word : (words A (t*b)).refines R)
    (tag : R.refines (ledger s F b t))
    (grid : R.refines (Natural.word s (offsets c V) (t*b))) (o : ℕ) :
    ∃ Q, (words A (t*b)).refines Q ∧ Q.refines R ∧
      Mesh.fine (Mesh.readings s c (moving V F) (t*b)) Q o ∧
      Mesh.fine (fixed s c F (t*b)) Q o ∧ entropy μ univ Q R ≤ refinementCost K o := by
  have y : radius (Mesh.readings s c (moving V F) (t*b)) R (reserve K) :=
    fun x z hz => (boxes v sub tag grid x z hz).1
  obtain ⟨M,read,prev,my,price⟩ := sharpen μ small (Mesh.known _ _ _ _) word y o
  have x : radius (fixed s c F (t*b)) M (reserve K) :=
    fun x z hz => (boxes v sub tag grid x z (prev x hz)).2
  obtain ⟨Q,r,nest,mx,fee⟩ := sharpen μ small (fixed_known _) read x o
  refine ⟨Q,r,nest.trans prev,my.mono nest,mx,?_⟩
  have e := slice_chain μ MeasurableSet.univ M Q R
  rw [Cells.pair_comm M Q,absorbed nest,Cells.pair_comm R M,absorbed prev] at e
  rw [e,refinementCost,multiplier,mul_add]
  exact add_le_add price fee


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! The extra label Z may contain colors and probability bins.
The ledger is charged under the unrestricted word law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable (p : Process A)

def seed (s : A → RatioMark K) (c : A → Space K) (V F : Plane K)
    (Z : Cells (Path A)) (b t : ℕ) :=
  (Natural.word s (offsets c V) (t*b)).pair (Z.pair (ledger s F b t))

theorem seed_known {b t : ℕ} {Z : Cells (Path A)} (h : (words A (t*b)).refines Z) :
    (words A (t*b)).refines (seed s c V F Z b t) := by
  have natural : (words A (t*b)).refines (Natural.word s (offsets c V) (t*b)) := by
    intro x y hy
    rw [Natural.word_at]
    exact Natural.depends _ _ _ hy
  exact natural.pair (h.pair (word_ledger _ _ _ _))

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem cost_le {μ : Measure (Path A)} [IsFiniteMeasure μ] {D : ℝ}
    (nn : 0 ≤ D) (dom : Dominates p.law μ D) (Y Z : Cells (Path A)) :
    entropy μ univ Y Z ≤ D * entropyOf p Y := by
  have loose : Z.refines (trivialCells A) := fun _ _ _ => mem_univ _
  refine (entropy_mono μ MeasurableSet.univ _ loose).trans ?_
  exact local_comparison _ _ nn (fun U hu T ht =>
    dom _ (((trivialCells A).part_meas hu).inter (Y.part_meas ht)))

theorem seed_price {μ : Measure (Path A)} [IsFiniteMeasure μ] {D : ℝ}
    (nn : 0 ≤ D) (dom : Dominates p.law μ D) (Z : Cells (Path A)) (b t : ℕ) :
    entropy μ univ (seed s c V F Z b t) (Natural.word s (offsets c V) (t*b)) ≤
      entropy μ univ Z (Natural.word s (offsets c V) (t*b)) + D * entropyOf p (ledger s F b t) := by
  let R := Natural.word s (offsets c V) (t*b)
  have self : R.refines R := fun _ => Subset.rfl
  have empty : entropy μ univ R R = 0 := by
    simp only [entropy,score,absorbed self,sub_self,integral_zero]
  change entropy μ univ (R.pair _) R ≤ _
  rw [slice_chain μ MeasurableSet.univ,empty,zero_add,absorbed self,
    slice_chain μ MeasurableSet.univ]
  exact add_le_add le_rfl (cost_le p nn dom _ _)


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! The common ledger has arbitrarily small cost per letter as
soon as the fixed rotations have zero rate. This includes every
virtually abelian action on the fixed directions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable (p : Process A)

theorem axis_rate (f : invariant s F) :
    rateOf (axis s F) p = rateOf (normalRotation f) p :=
  (Similarity.rate_eq p (fun a => (s a).pos.ne') (visible s F)).trans (visible_rate f p)

theorem ledger_price (s : A → RatioMark K) (F : Plane K) (b t : ℕ) :
    entropyOf p (ledger s F b t) ≤
      (t:ℝ) * entropyOf p (productLabel (axis s F) b) +
        Fintype.card A * (Real.log (((t*b:ℕ):ℝ)+1) / Real.log 2) := by
  have self : (ledger s F b t).refines (ledger s F b t) := fun _ => Subset.rfl
  unfold ledger at self
  exact (entropy_two p self).trans
    (add_le_add (Affine.record_cost p (axis s F) b t) (Similarity.price p _))

theorem ledger_small (f : invariant s F) (zero : rateOf (normalRotation f) p = 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      entropyOf p (ledger s F b t) ≤ ε * ((t*b:ℕ):ℝ) := by
  have lim := rate_limit (axis s F) p
  rw [axis_rate p f,zero] at lim
  filter_upwards [lim.eventually_lt_const (half_pos pos),eventually_gt_atTop 0] with b small live
  have first := ((div_lt_iff₀ (by exact_mod_cast live : (0:ℝ)<b)).mp small).le
  have fees := Similarity.negligible (Fintype.card A)
  obtain ⟨N,ok⟩ := eventually_atTop.mp (fees.eventually_lt_const (half_pos pos))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with t cap high
  have le : N ≤ t*b := cap.trans (Nat.le_mul_of_pos_right t live)
  have second := ((div_lt_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos high live) :
      (0:ℝ) < ↑(t*b))).mp (ok (t*b) le)).le
  refine (ledger_price p s F b t).trans ?_
  have e := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg t)
  rw [Nat.cast_mul] at second ⊢
  linarith only [e,second]


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Produce the initial partition required by the geometric
argument from the chosen color and bin label Z. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable (p : Process A)
    (μ : Measure (Path A)) [IsFiniteMeasure μ]

theorem prepare (v : invariant s V) (sub : V ≤ F) {b t : ℕ} {Z : Cells (Path A)}
    (word : (words A (t*b)).refines Z) {D : ℝ}
    (small : μ.real univ ≤ 1) (nn : 0 ≤ D) (dom : Dominates p.law μ D) (o : ℕ) :
    ∃ Q, (words A (t*b)).refines Q ∧ Q.refines (seed s c V F Z b t) ∧
      Mesh.fine (Mesh.readings s c (moving V F) (t*b)) Q o ∧
      Mesh.fine (fixed s c F (t*b)) Q o ∧
      entropy μ univ Q (Natural.word s (offsets c V) (t*b)) ≤
        entropy μ univ Z (Natural.word s (offsets c V) (t*b)) +
        D * entropyOf p (ledger s F b t) + refinementCost K o := by
  let G := Natural.word s (offsets c V) (t*b)
  let R := seed s c V F Z b t
  have tag : R.refines (ledger s F b t) := fun _ _ h => h.2.2
  have grid : R.refines G := fun _ _ h => h.1
  obtain ⟨Q,w,prev,my,mx,h⟩ := Record.refine μ small v sub
    (seed_known word) tag grid o
  refine ⟨Q,w,prev,my,mx,?_⟩
  have e := slice_chain μ MeasurableSet.univ R Q G
  rw [Cells.pair_comm R Q,absorbed prev,Cells.pair_comm G R,absorbed grid] at e
  change entropy μ univ Q G ≤ _
  rw [e]
  exact add_le_add (seed_price p nn dom Z b t) h

omit [Nonempty A] [IsFiniteMeasure μ] in
theorem tests_mono {J T U : Type*} [Fintype J] [Fintype T] [Fintype U]
    {a : A → RatioMark J} {z : A → Space J} {E : Space J →ₗ[ℝ] (U → ℝ)}
    {X : T → Path A → ℝ} {n o C M : ℕ} {κ low : ℝ} {O Q R : Cells (Path A)}
    (prev : Q.refines R)
    (test : Weave.Data.localTests μ O R a z E X n o C M κ low) :
    Weave.Data.localTests μ O Q a z E X n o C M κ low := by
  intro j hj L even high small D cluster pos
  exact test j hj L even high small D (fun x hx y hy =>
    ⟨prev _ (cluster x hx y hy).1,(cluster x hx y hy).2⟩) pos


end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Inputs independent of the eventual preliminary block length.
Colors and probability bins may be carried by a single finite
label. Only the final scalar and fixed linear product are known
to the geometric tests. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record
open Levels

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def common (s : A → RatioMark K) (F : Plane K) (Z : Cells (Path A)) (n : ℕ) :=
  Z.pair ((Similarity.counts A n).pair (productLabel (axis s F) n))

theorem common_seed (s : A → RatioMark K) (c : A → Space K) (V F : Plane K)
    (Z : Cells (Path A)) (b t : ℕ) :
    (seed s c V F Z b t).refines (common s F Z (t*b)) := by
  intro x y h
  exact ⟨h.2.1,h.2.2.2,(product_eq _ _ _ _).mpr (axis_eq h.2.2)⟩

structure Sample (r : ClockRange s) (norm : Layout.normalized s c)
    (p : Process A) (V F : Plane K) (g : ℕ → ℕ) (D : ℝ)
    (C M : ℕ) (κ low : ℝ) (n : ℕ) where
  keep : Measure (Path A)
  law : Measure (Path A)
  [keepFinite : IsFiniteMeasure keep]
  [lawFinite : IsFiniteMeasure law]
  sub : keep ≤ p.law
  cover : covers (words A n) keep law
  density : Dominates p.law law D
  small : law.real univ ≤ 1
  mass : floorMass law (words A n) (C*(n+1))
  observe : Cells (Path A)
  capture : ∃ R, (((sourcePoint r (normalized norm V)).read R).pair
    (gap A n (g n))).refines observe
  label : Cells (Path A)
  read : (words A n).refines label
  offset : ℕ
  B : ℕ → Set (Path A)
  H : ℝ
  events : Annulus.events (words A n) B
  screen : Annulus.retained law (words A n) (common s F label n)
    (Mesh.readings s c (moving V F) n) (fixed s c F n) offset B
  budget : Annulus.expense law B H
  packet : Weave.Data.localTests law observe (common s F label n)
    s c (moving V F) (fixed s c F n) n offset C M κ low

attribute [instance] Sample.keepFinite Sample.lawFinite

namespace Sample
variable {r : ClockRange s} {norm : Layout.normalized s c}
    {p : Process A} {g : ℕ → ℕ} {D : ℝ}
    {C M : ℕ} {κ low : ℝ} {n : ℕ}
    (q : Sample r norm p V F g D C M κ low n)

def cost := entropy q.law univ q.label (Natural.word s (offsets c V) n) +
  refinementCost K q.offset

def lost := (p.law - q.keep).real univ * (Real.log (Fintype.card A) / Real.log 2)

end Sample

end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! Add the cheap ledger and initial mesh without changing
either the retained word law or the packet observation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record
open Levels

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

namespace Sample
variable {r : ClockRange s} {norm : Layout.normalized s c}
    {p : Process A} {g : ℕ → ℕ} {D : ℝ}
    {C M : ℕ} {κ low : ℝ} {n : ℕ}

theorem certificate (v : invariant s V) (f : invariant s F) (sub : V ≤ F)
    (nn : 0 ≤ D) {b t : ℕ} (positive : 0 < b)
    (q : Sample r norm p V F g D C M κ low (t*b)) :
    ∃ z : Annulus.Certificate r norm p V g D K K K C M κ low (t*b),
      (z.entries:ℝ) ≤ (Fintype.card A:ℝ)^b * ((t*b:ℕ):ℝ) ∧ z.H = q.H ∧
      z.lost = q.lost ∧ z.initialCost ≤ q.cost + D * entropyOf p (ledger s F b t) := by
  obtain ⟨Q,word,prev,my,mx,cost⟩ :=
    prepare p q.law v sub q.read q.small nn q.density q.offset
  have tag : Q.refines (ledger s F b t) := fun x _ hy => (prev x hy).2.2
  have prior := prev.trans (common_seed s c V F q.label b t)
  obtain ⟨N,size,code⟩ := dictionary (c := c) f tag positive
  let z : Annulus.Certificate r norm p V g D K K K C M κ low (t*b) := {
    keep := q.keep
    law := q.law
    sub := q.sub
    cover := q.cover
    density := q.density
    small := q.small
    mass := q.mass
    observe := q.observe
    capture := q.capture
    a := s
    v := c
    E := moving V F
    X := fixed s c F (t*b)
    root := Q
    offset := q.offset
    start := word
    grid := fun x _ hy => (prev x hy).1
    fixed := fixed_known _
    moving_box := my
    fixed_box := mx
    entries := N
    code := code
    B := q.B
    H := q.H
    events := q.events
    screen := fun j x y hy => q.screen j x y (prior x hy)
    budget := q.budget
    packet := tests_mono q.law prior q.packet
    decode := Record.decode v f tag
  }
  refine ⟨z,size,rfl,rfl,?_⟩
  exact cost.trans_eq (add_right_comm _ _ _)

end Sample

end Record
end CutOverlaps.Dictionary.MetricCode
end

/-! It suffices to establish the small reverse covers and packet
observations on one splitting V ≤ F of each strict quotient for
which the fixed rotations have zero entropy rate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Record
open Levels

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def geometric (r : ClockRange s) (norm : Layout.normalized s c) (p : Process A)
    (V F : Plane K) :=
  ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℕ) (D : ℝ) (C M : ℕ) (κ low : ℝ),
    Information.Short g ∧ 0 ≤ D ∧ 0 < C ∧ 0 < M ∧ Even M ∧ 0 < κ ∧
      16 ≤ κ * M ∧ 32 ≤ low ∧
      ∀ b : ℕ, 0 < b → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ t ≥ m,
        ∃ q : Sample r norm p V F g D C M κ low (t*b),
          q.cost ≤ ε*((t*b:ℕ):ℝ) ∧ q.lost ≤ ε ∧ q.H ≤ δ*((t*b:ℕ):ℝ)

variable (r : ClockRange s) (norm : Layout.normalized s c) (p : Process A)

theorem geometric.evidence (v : invariant s V) (f : invariant s F) (sub : V ≤ F)
    (zero : rateOf (normalRotation f) p = 0) (h : geometric r norm p V F) :
    Annulus.evidence r norm p V K K K := by
  intro ε pos
  obtain ⟨g,D,C,M,κ,low,short,nn,hc,hm,even,hp,many,high,find⟩ := h (ε/2) (half_pos pos)
  obtain ⟨τ,live,room⟩ := Annulus.slack nn (half_pos pos)
  obtain ⟨b,small,good⟩ := ((ledger_small p f zero live).and (eventually_gt_atTop 0)).exists
  obtain ⟨N,enough⟩ := eventually_atTop.mp small
  refine ⟨g,D,C,M,κ,low,(Fintype.card A:ℝ)^b,short,nn,hc,hm,even,hp,many,high,?_⟩
  intro δ hd m
  obtain ⟨t,lt,q,cost,lost,fee⟩ := find b good δ hd (max N m)
  obtain ⟨z,size,annular,miss,charge⟩ := q.certificate v f sub nn good
  have highN := (le_max_left _ _).trans lt
  have late := ((le_max_right _ _).trans lt).trans (Nat.le_mul_of_pos_right t good)
  refine ⟨t*b,late,z,?_,miss.trans_le (lost.trans (half_le_self pos.le)),size,annular.trans_le fee⟩
  have one := room _ _ (enough t highN)
  have positive : 0 ≤ entropyOf p (ledger s F b t) :=
    entropy_nonneg _ MeasurableSet.univ _ _
  have nonneg := mul_nonneg nn positive
  linarith only [one,nonneg,cost,charge]

include norm in
theorem span_of_geometric (contract : ∀ a, (s a).ratio < 1) (hp : p.Positive)
    {L : Plane K} (l : invariant s L) {b : A → Space K} (into : ∀ i, b i ∈ L)
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    (build : ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
      0 < rateOf (normalRotation v) p → strictAbove r norm p V →
      ∃ F, V ≤ F ∧ ∃ f : invariant s F, rateOf (normalRotation f) p = 0 ∧
        geometric r norm p V F) : onSpan l into p := by
  apply span_of_trials r norm p contract hp l into pos eq
  intro V le v dim rate high
  obtain ⟨T,sub,f,zero,ok⟩ := build V le v dim rate high
  exact Annulus.evidence.available r norm p (geometric.evidence r norm p v f sub zero ok)


end Record
end CutOverlaps.Dictionary.MetricCode
end
