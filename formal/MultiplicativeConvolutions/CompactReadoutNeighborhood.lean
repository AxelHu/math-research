import MultiplicativeConvolutions.GenuineRetainedBlocks
import Mathlib.Topology.MetricSpace.Thickening
/-! A strict rate on the typical derivative gives an entire physical neighborhood whose derivative matrices lie in a single compact high-rate budget family. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactReadoutNeighborhood
open Set MeasureTheory Metric Filter Topology
open MultiplicativeConvolutions.ClockMatrixObservations MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower MultiplicativeConvolutions.CompactSubsystemCoding
variable {X I J : Type*} [MetricSpace X] [ProperSpace X] [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
theorem local_family (C : ∀ i,CodingData (E i) (m i)) (A : X→J→I→ℝ) {K : Set X} (hK : IsCompact K)
    (hA : ContinuousOn A K) {x : X} (hx : x∈interior K) (D : (J→I→ℝ)→ℝ) {β : ℝ} (hh : β<D (A x))
    (hD : ∀ B : ℕ,LowerSemicontinuous (fun P : Budget (J:=J) C B=>D P.val)) :
    ∃ (V : Set X) (B : ℕ) (T : Set (Budget (J:=J) C B)),IsOpen V ∧ x∈V ∧ V⊆K ∧ IsCompact T ∧
      (∀ P∈T,β<D P.val) ∧ ∀ y∈V,∃ P∈T,A y=P.val := by
  classical
  let f (y:X) (j:J):=diameterBudget (A y) C j
  have hcont : ContinuousOn f K:=continuousOn_pi.mpr (fun j=>by
    apply continuousOn_finset_sum
    intro i _
    exact ((((continuous_apply i).comp (continuous_apply j)).comp_continuousOn hA).abs).mul_const _)
  obtain ⟨L,hL⟩:=hK.exists_bound_of_continuousOn hcont
  let B:=⌈L⌉₊
  have hbound (y) (hy : y∈K) (j) : diameterBudget (A y) C j≤B:=
    (le_abs_self _).trans ((norm_le_pi_norm (f y) j).trans ((hL y hy).trans (Nat.le_ceil _)))
  let A' (y:K) : Budget (J:=J) C B:=⟨A y.val,hbound y.val y.property⟩
  have hA' : Continuous A':=hA.restrict.subtype_mk _
  have ho : IsOpen {y : K | β<D (A' y).val}:=(hD B).isOpen_preimage β |>.preimage hA'
  obtain ⟨W,hW,hEq⟩:=isOpen_induced_iff.mp ho
  have conv (y : K) : y.val∈W ↔ β<D (A' y).val:=Set.ext_iff.mp hEq y
  have hxW := (conv ⟨x,interior_subset hx⟩).2 hh
  obtain ⟨d,hd,hdS⟩:=Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_interior.inter hW).mem_nhds (show x∈interior K∩W from ⟨hx,hxW⟩))
  let G:=closedBall x d
  have hGK : G⊆K:=fun y hy=>interior_subset (hdS hy).1
  let Lf (y:G) : Budget (J:=J) C B:=A' ⟨y.val,hGK y.property⟩
  have hc : Continuous Lf:=hA'.comp (continuous_subtype_val.subtype_mk _)
  letI : CompactSpace G:=isCompact_iff_compactSpace.mp (isCompact_closedBall x d)
  refine ⟨ball x d,B,range Lf,isOpen_ball,mem_ball_self hd,ball_subset_closedBall.trans hGK,isCompact_range hc,?_,?_⟩
  · rintro _ ⟨y,rfl⟩;exact (conv _).1 (hdS y.property).2
  · intro y hy;exact ⟨Lf ⟨y,ball_subset_closedBall hy⟩,⟨_,rfl⟩,rfl⟩
end MultiplicativeConvolutions.CompactReadoutNeighborhood
