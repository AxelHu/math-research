import MultiplicativeConvolutions.OriginalLocalCylinderPartition
import MultiplicativeConvolutions.DependentShiftedCuts

/-! The first-hit pieces have compact original physical images: these
are images of genuine closed prefix cylinders in the compact symbolic
product, and coding is continuous even for overlapping systems. -/
noncomputable section
namespace MultiplicativeConvolutions.TrueCylinderGeometry
open Set Filter Topology MeasureTheory
open MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.FirstGoodCylinders
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.DependentShiftedCuts
open scoped Classical
variable {I : Type*} {m : I→ℕ} {E : I→Set ℝ}
theorem code_continuous {J : ℕ} {A : Set ℝ} (C : CodingData A J) : Continuous C.code := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := common_prefix_depth C hε
  have hq : ∀ᶠ y in 𝓝 x,∀ i : Fin N,y i.val=x i.val := eventually_all.mpr (fun i=>
    (continuous_apply i.val).continuousAt.preimage_mem_nhds ((isOpen_discrete {x i.val}).mem_nhds rfl))
  exact hq.mono (fun y hy=>hN N le_rfl y x (fun j hj=>hy ⟨j,hj⟩))

theorem point_continuous (C : ∀ i,CodingData (E i) (m i)) : Continuous (point C) :=
  continuous_pi (fun i=>(code_continuous (C i)).comp (continuous_apply i))

variable (s : ∀ i,Fin (m i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
def clockWord (t : ℝ) (x : Path m) :
    Joint m (rootCut s ha hA t x) := fun i=>
      ⟨⟨rootCut s ha hA t x i,Nat.lt_succ_self _⟩,fun j=>x i j⟩

theorem cell_is_stopCell (t : ℝ) (x : Path m) :
    {y | key s ha hA t y=key s ha hA t x}=stopCell (clockWord s ha hA t x) := by
  ext y
  change key s ha hA t y=key s ha hA t x ↔ _
  rw [eq_comm,key_eq_iff]
  change (∀ i j,j<rootCut s ha hA t x i→x i j=y i j) ↔ y∈Set.univ.pi _
  rw [Set.mem_univ_pi]
  constructor
  · intro h i
    exact (MultiplicativeConvolutions.StoppedCylinders.mem_cell_iff _ _).mpr (fun j=>(h i j j.isLt).symm)
  · intro h i j hj
    exact ((MultiplicativeConvolutions.StoppedCylinders.mem_cell_iff _ _).mp (h i) ⟨j,hj⟩).symm

theorem compact_root_fiber (t : ℝ) (x : Path m) : IsCompact {y | key s ha hA t y=key s ha hA t x} := by
  have he : {y | key s ha hA t y=key s ha hA t x}=⋂ (i : I) (j : Fin (rootCut s ha hA t x i)),{y : Path m | y i j=x i j} := by
    ext y;rw [Set.mem_iInter₂];change key s ha hA t y=key s ha hA t x ↔ _
    rw [eq_comm,key_eq_iff]
    exact ⟨fun h i j=>(h i j j.isLt).symm,fun h i j hj=>(h i ⟨j,hj⟩).symm⟩
  rw [he]
  exact (isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_eq ((continuous_apply j.val).comp (continuous_apply i)) continuous_const).isCompact

theorem compact_image (C : ∀ i,CodingData (E i) (m i)) (t : ℝ) (x : Path m) :
    IsCompact (point C '' {y | key s ha hA t y=key s ha hA t x}) :=
  (compact_root_fiber s ha hA t x).image (point_continuous C)
end MultiplicativeConvolutions.TrueCylinderGeometry
