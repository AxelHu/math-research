import CutOverlaps.RotationComparison
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! The operator metric on the orthogonal group. The instances live in
this namespace so downstream files can use the original algebra unchanged. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace CompactTurn
open Orbit Rotor
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}

scoped instance turnMetric : MetricSpace (Turn K) :=
  MetricSpace.induced Rotor.matrix matrix_injective inferInstance

theorem matrix_isometry : Isometry (Rotor.matrix (K := K)) :=
  isometry_iff_dist_eq.mpr fun _ _ => rfl

theorem dist_gap (U W : Turn K) : dist U W = Rotor.gap U W := rfl

theorem dist_one (U : Turn K) : dist U 1 = Rotor.step U := rfl

theorem inverse (U W : Turn K) : dist U⁻¹ W⁻¹ = dist U W := by
  have h := Rotor.left W U⁻¹ W⁻¹
  have a := Rotor.right U (W*U⁻¹) (W*W⁻¹)
  rw [inv_mul_cancel_right,mul_inv_cancel,one_mul] at a
  rw [mul_inv_cancel] at h
  exact h.symm.trans (a.symm.trans (gap_symm _ _))

theorem mul_dist (U W Y Z : Turn K) : dist (U*W) (Y*Z) ≤ dist U Y + dist W Z :=
  (gap_triangle _ (Y*W) _).trans_eq (congrArg₂ (· + ·) (Rotor.right W U Y) (Rotor.left Y W Z))

scoped instance turnGroup : IsTopologicalGroup (Turn K) where
  continuous_inv := (isometry_iff_dist_eq.mpr inverse).continuous
  continuous_mul := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
    rintro ⟨U,W⟩ ⟨Y,Z⟩
    rw [Prod.dist_eq]
    refine (mul_dist U W Y Z).trans ?_
    norm_num only [NNReal.coe_ofNat,two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem compact_iff : Rotor.compact H ↔ IsCompact (H : Set (Turn K)) :=
  (matrix_isometry (K := K)).isEmbedding.isCompact_iff.symm

theorem matrix_range : Set.range (Rotor.matrix (K := K)) =
    ⋂ x, {X : Endo K | ‖X x‖ = ‖x‖} := by
  ext X
  rw [mem_iInter]
  constructor
  · rintro ⟨U,rfl⟩ x
    exact U.norm_map x
  intro h
  let f : Space K →ₗᵢ[ℝ] Space K := ⟨X.toLinearMap,h⟩
  exact ⟨f.toLinearIsometryEquiv rfl,rfl⟩

scoped instance turnCompact : CompactSpace (Turn K) := by
  rw [←isCompact_univ_iff,(matrix_isometry (K := K)).isEmbedding.isCompact_iff,image_univ]
  refine (isCompact_closedBall (0 : Endo K) 1).of_isClosed_subset ?_ ?_
  · rw [matrix_range]
    exact isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const
  rintro _ ⟨U,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact matrix_norm U

end CompactTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! A limit of arbitrary powers of rotations converging to one lies
in the identity component. The proof works in every compact group
equipped with an invariant metric. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace CompactTurn
open Orbit Rotor
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}

def component (H : Subgroup (Turn K)) : Subgroup (Turn K) :=
  (Subgroup.connectedComponentOfOne H).map H.subtype

theorem connected (H : Subgroup (Turn K)) :
    IsPreconnected (component H : Set (Turn K)) :=
  (isPreconnected_connectedComponent (x := (1 : H))).image _
    (continuous_subtype_val.continuousOn)

theorem within (H : Subgroup (Turn K)) : component H ≤ H := by
  rintro _ ⟨U,_,rfl⟩
  exact U.property

theorem component_eq (H : Subgroup (Turn K)) :
    (component H : Set (Turn K)) = connectedComponentIn (H : Set (Turn K)) 1 := by
  rw [connectedComponentIn_eq_image H.one_mem]
  rfl

theorem compact_component (H : Subgroup (Turn K)) [CompactSpace H] :
    IsCompact (component H : Set (Turn K)) :=
  (isClosed_connectedComponent (x := (1 : H))).isCompact.image continuous_subtype_val

variable [CompactSpace H]

theorem clopen_powers {S : Set H} (cl : IsClopen S) (one : 1 ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U : H, Rotor.step U.val < ε → ∀ n : ℕ, U^n ∈ S := by
  obtain ⟨δ,pd,ok⟩ := cl.isClosed.isCompact.exists_thickening_subset_open cl.isOpen
    (Set.Subset.refl S)
  refine ⟨δ,pd,fun U tiny n => ?_⟩
  induction n with
  | zero => rwa [pow_zero]
  | succ n ih =>
    refine ok (Metric.mem_thickening_iff.mpr ⟨U^n,ih,?_⟩)
    rw [pow_succ]
    change Rotor.gap ((U^n : H).val * U.val) (U^n : H).val < δ
    simpa only [mul_one] using (Rotor.left (U^n : H).val U.val 1).trans_lt tiny

theorem power_limit {u : ℕ → H} {k : ℕ → ℕ} {Y : H}
    (small : Tendsto (fun i => Rotor.step (u i).val) atTop (𝓝 0))
    (lim : Tendsto (fun i => (u i)^(k i)) atTop (𝓝 Y)) :
    Y.val ∈ component H := by
  refine ⟨Y,?_,rfl⟩
  change Y ∈ connectedComponent (1 : H)
  rw [connectedComponent_eq_iInter_isClopen]
  refine mem_iInter.mpr fun S => ?_
  obtain ⟨ε,pos,all⟩ := clopen_powers S.property.1 S.property.2
  exact S.property.1.isClosed.mem_of_tendsto lim
    ((small.eventually_lt_const pos).mono (fun i hi => all _ hi (k i)))

end CompactTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! The closed derived group of the identity component is connected
and respected by all continuous endomorphisms of the ambient rotations
that preserve the given subgroup. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace CompactTurn
open Orbit Rotor
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}

def derived (G : Subgroup (Turn K)) : Subgroup (Turn K) :=
  (⁅component G,component G⁆).topologicalClosure

theorem derived_closed (G : Subgroup (Turn K)) :
    IsClosed (derived G : Set (Turn K)) := Subgroup.isClosed_topologicalClosure _

theorem bracket (a : U ∈ component G) (b : W ∈ component G) :
    ⁅U,W⁆ ∈ derived G := Subgroup.le_topologicalClosure _
  (Subgroup.commutator_mem_commutator a b)

theorem bracket_connected (G : Subgroup (Turn K)) :
    IsPreconnected ((⁅component G,component G⁆ : Subgroup (Turn K)) : Set (Turn K)) := by
  let S := ⁅component G,component G⁆
  let Y := (component G : Set (Turn K)) ×ˢ (component G : Set (Turn K))
  let f : Turn K × Turn K → Turn K := fun p => ⁅p.1,p.2⁆
  have co : Continuous f := by
    unfold f
    simp only [commutatorElement_def]
    fun_prop
  have conn := ((connected G).prod (connected G)).image f co.continuousOn
  have sub : f '' Y ⊆ S := by
    rintro _ ⟨⟨U,W⟩,h,rfl⟩
    exact Subgroup.commutator_mem_commutator h.1 h.2
  have live : 1 ∈ f '' Y := ⟨(1,1),⟨(component G).one_mem,(component G).one_mem⟩,
    by simp [f]⟩
  have cover : f '' Y ⊆ component S := by
    rw [component_eq]
    exact conn.subset_connectedComponentIn live sub
  have same : component S = S := le_antisymm (within S)
    (Subgroup.commutator_le.mpr fun U hu W hw => cover ⟨(U,W),⟨hu,hw⟩,rfl⟩)
  have q := connected S
  rw [same] at q
  exact q

theorem derived_connected (G : Subgroup (Turn K)) :
    IsPreconnected (derived G : Set (Turn K)) :=
  (bracket_connected G).closure

theorem preserved (G : Subgroup (Turn K)) (f : Turn K →* Turn K)
    (cont : Continuous f) (ok : ∀ U ∈ G, f U ∈ G) :
    ∀ U ∈ component G, f U ∈ component G := by
  have sub : f '' (component G : Set (Turn K)) ⊆ G := by
    rintro _ ⟨U,hu,rfl⟩
    exact ok U (within G hu)
  have live : 1 ∈ f '' (component G : Set (Turn K)) :=
    ⟨1,(component G).one_mem,map_one _⟩
  have inside := ((connected G).image f cont.continuousOn).subset_connectedComponentIn live sub
  rw [←component_eq G] at inside
  exact fun U hu => inside (mem_image_of_mem _ hu)

theorem normal (G : Subgroup (Turn K)) (f : Turn K →* Turn K)
    (cont : Continuous f) (ok : ∀ U ∈ G, f U ∈ G) :
    ∀ U ∈ derived G, f U ∈ derived G := by
  have keep := preserved G f cont ok
  have sub : ⁅component G,component G⁆ ≤ (derived G).comap f := by
    refine Subgroup.commutator_le.mpr fun U hu W hw => ?_
    change f ⁅U,W⁆ ∈ derived G
    rw [map_commutatorElement]
    exact bracket (keep _ hu) (keep _ hw)
  exact fun _ h => Subgroup.topologicalClosure_minimal _ sub
    ((derived_closed G).preimage cont) h

end CompactTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! The second-order estimate lands in the identity component for every
limiting direction, including those chosen without a stabilizer. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace CompactTurn
open Orbit Rotor
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}

variable {u : ℕ → H}

theorem times (pos : ∀ i, 0 < Rotor.step (u i).val)
    (small : Tendsto (fun n => Rotor.step (u n).val) atTop (𝓝 0)) (nn : 0 ≤ t) :
    Tendsto (fun n => Rotor.count t (u n).val * Rotor.step (u n).val) atTop (𝓝 t) := by
  have lo := tendsto_const_nhds (x := t) |>.sub small
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds ?_ ?_
  · intro n
    have h := (div_lt_iff₀ (pos n)).mp (Nat.lt_floor_add_one (t/Rotor.step (u n).val))
    exact sub_le_iff_le_add.mpr (by simpa only [Rotor.count,add_mul,one_mul] using h.le)
  intro n
  exact (le_div_iff₀ (pos n)).mp (Nat.floor_le (div_nonneg nn (step_nn _)))

theorem reach [CompactSpace H] (pos : ∀ i, 0 < Rotor.step (u i).val)
    (small : Tendsto (fun n => Rotor.step (u n).val) atTop (𝓝 0))
    (lim : Tendsto (fun n => Rotor.direction (u n).val) atTop (𝓝 X)) :
    follow (component H) X := by
  intro t nn
  let k (n : ℕ) := Rotor.count t (u n).val
  let v (n : ℕ) := u n ^ k n
  obtain ⟨Y,a,inc,conv⟩ := CompactSpace.tendsto_subseq v
  have mem := power_limit (u := u ∘ a) (k := k ∘ a) (small.comp inc.tendsto_atTop) conv
  refine ⟨Y.val,mem,fun y => ?_⟩
  have here := evaluate (((matrix_isometry (K := K)).continuous.comp
    (continuous_subtype_val (p := fun V => V ∈ H))).continuousAt.tendsto.comp conv) y
  have dt := (times pos small nn).comp inc.tendsto_atTop
  have dy := (evaluate lim y).comp inc.tendsto_atTop
  have const : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  exact ⟨le_of_tendsto_of_tendsto' (here.sub const).norm (dt.mul dy.norm)
    (fun n => velocity (pos (a n)) y _),
    le_of_tendsto_of_tendsto' (here.sub (const.add (dt.smul dy))).norm
      ((dt.pow 2).mul_const ‖y‖) (fun n => Rotor.remainder (pos (a n)) y _)⟩

end CompactTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! In a compact matrix group all sufficiently small rotations already
belong to the identity component. The argument uses only first differences,
powers and the clopen description of a connected component. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace CompactTurn
open Orbit Rotor
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}

theorem closer (H : Subgroup (Turn K)) [CompactSpace H] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U : H, 0 < Rotor.step U.val → Rotor.step U.val < ε →
      ∃ V ∈ component H, Rotor.gap U.val V < Rotor.step U.val := by
  by_contra! h
  choose u pos tiny far using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have small : Tendsto (fun n => Rotor.step (u n).val) atTop (𝓝 0) :=
    squeeze_zero (fun _ => step_nn _) (fun n => (tiny n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have bounded (i : ℕ) : Rotor.direction (u i).val ∈ Metric.closedBall (0 : Endo K) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,direction_norm (pos i)]
  obtain ⟨X,_,a,inc,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have live := small.comp inc.tendsto_atTop
  have flow := reach (u := u ∘ a) (X := X) (fun i => pos _) live lim
  have enough := live.add (lim.sub_const X).norm
  rw [sub_self,norm_zero,add_zero] at enough
  obtain ⟨n,near⟩ := (enough.eventually_lt_const zero_lt_one).exists
  obtain ⟨U,hu,follows⟩ := flow _ (pos (a n)).le
  exact not_lt_of_ge (far (a n) U hu) ((Rotor.close (pos (a n))
    (fun y => (follows y).2)).trans_lt (mul_lt_of_lt_one_right (pos (a n)) near))

theorem radius (H : Subgroup (Turn K)) [CompactSpace H] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, Rotor.step U < ε → U ∈ component H := by
  obtain ⟨ε,pos,approach⟩ := closer H
  refine ⟨ε,pos,fun U hu near => ?_⟩
  obtain ⟨W,hw,least⟩ := (compact_component H).exists_isMinOn
    ⟨1,(component H).one_mem⟩ (continuous_const.dist continuous_id).continuousOn
    (f := fun V => dist U V)
  by_cases h : U = W
  · exact h.symm ▸ hw
  let Z : H := ⟨U*W⁻¹,H.mul_mem hu (H.inv_mem (within H hw))⟩
  have len : Rotor.step Z.val = dist U W := step_quotient U W
  have large : 0 < Rotor.step Z.val := len.symm ▸ (dist_pos.mpr h)
  have small := len.trans_lt ((least (component H).one_mem).trans_lt near)
  obtain ⟨V,hv,closer⟩ := approach Z large small
  have le := least ((component H).mul_mem hv hw)
  have eq := Rotor.right W (U*W⁻¹) V
  rw [inv_mul_cancel_right] at eq
  exact False.elim (not_lt_of_ge le (eq.trans_lt (closer.trans_eq len)))

end CompactTurn
end CutOverlaps.Dictionary.MetricCode
end

/-! The compact subgroup needed by the comparison argument is canonical.
The coupling will be constructed on this group. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace CompactTurn
open Orbit Rotor
open scoped commutatorElement
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U W : Turn K} {x y : Space K} {X : Endo K} {t b ε : ℝ}
variable {A : Type*} {s : A → RatioMark K} {V : Plane K}

def hull (s : A → RatioMark K) := (Nearby.generated s).topologicalClosure

def kernel (s : A → RatioMark K) := derived (hull s)

theorem kernel_compact (s : A → RatioMark K) : Rotor.compact (kernel s) :=
  compact_iff.mpr (derived_closed _).isCompact

theorem kernel_connected (s : A → RatioMark K) :
    IsPreconnected (kernel s : Set (Turn K)) := derived_connected _

theorem carries (s : A → RatioMark K) : Nearby.Carries s (kernel s) := by
  constructor
  · intro i
    let U := (s i).unitaryPart
    have u : U ∈ hull s := (Nearby.generated s).le_topologicalClosure (Nearby.letters s i)
    let f : Turn K →* Turn K := (MulAut.conj U⁻¹).toMonoidHom
    have form (Y : Turn K) : f Y = U⁻¹*Y*U := by
      change U⁻¹*Y*(U⁻¹)⁻¹ = _
      rw [inv_inv]
    have cont : Continuous f := by
      rw [show (f : Turn K → Turn K) = fun Y => U⁻¹*Y*U from funext form]
      fun_prop
    have keep (Y : Turn K) (hy : Y ∈ hull s) : f Y ∈ hull s :=
      (form Y).symm ▸ (hull s).mul_mem ((hull s).mul_mem ((hull s).inv_mem u) hy) u
    intro W hw
    exact (form W) ▸ normal _ f cont keep _ hw
  letI : CompactSpace (hull s) :=
    isCompact_iff_compactSpace.mp (Nearby.generated s).isClosed_topologicalClosure.isCompact
  obtain ⟨ε,pos,near⟩ := radius (hull s)
  refine ⟨ε,pos,fun U hu su W hw sw => ?_⟩
  have u := near U ((Nearby.generated s).le_topologicalClosure hu) su
  have w := near W ((Nearby.generated s).le_topologicalClosure hw) sw
  have h := bracket ((component (hull s)).inv_mem u) ((component (hull s)).inv_mem w)
  simpa only [commutatorElement_def,inv_inv,mul_inv_rev,mul_assoc] using h

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem comparison {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    (ctl : Independent.controlled p ν)
    (draw : Rhythm.Steady s ⊥ (kernel s : Set (Turn K)) ν) :
    Nearby.Comparison p s :=
  ⟨kernel s,kernel_compact s,carries s,ν,fun _ => inferInstance,ctl,draw⟩

end CompactTurn
end CutOverlaps.Dictionary.MetricCode
end
