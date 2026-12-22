import CutOverlaps.PairOpenFamily
import RealMultipliers.Coordinates

/-! Realizing a family on a bounded domain without altering
multipliers. A nonzero affine rescaling of any generator is
allowed, to give the chart derivative one at a chosen point. -/

noncomputable section
open Filter Set Topology Function Metric
namespace RealMultipliers.OpenFamily

variable {Ω U : Set ℂ} {h k : ℂ → ℂ} {ι : Type*} {φ : ι → ℂ → ℂ}

theorem chart (op : IsOpen Ω) (hol : AnalyticOnNhd ℂ h Ω) (inj : InjOn h Ω) :
    Chart Ω (h '' Ω) h (invFunOn h Ω) := by
  have reg (z : ℂ) (hz : z ∈ Ω) := no_critical op hol inj hz
  have target : IsOpen (h '' Ω) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    rw [←(hol _ hz).hasStrictDerivAt.map_nhds_eq (reg _ hz)]
    exact image_mem_map (op.mem_nhds hz)
  have left := inj.leftInvOn_invFunOn
  refine ⟨op,target,mapsTo_image _ _,?_,left,?_,hol,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rwa [left hz]
  · rintro _ ⟨z,hz,rfl⟩
    rw [left hz]
  apply DifferentiableOn.analyticOnNhd _ target
  rintro _ ⟨z,hz,rfl⟩
  have localInv := (hol _ hz).hasStrictDerivAt.to_local_left_inverse (reg _ hz)
    ((op.eventually_mem hz).mono fun _ hx => left hx)
  exact localInv.hasDerivAt.differentiableAt.differentiableWithinAt

variable (F : OpenFamily Ω φ)
include F

theorem bounded_family (C : Chart Ω U h k) (bound : Bornology.IsBounded U) :
    Family U (conjugate h k φ) := by
  have onto : h '' Ω = U :=
    Subset.antisymm C.forward.image_subset (fun _ hy => ⟨_,C.backward hy,C.right hy⟩)
  have conn : IsConnected U := onto ▸ F.conn.image _ C.hol.continuousOn
  refine ⟨⟨C.target,conn,bound⟩,fun i => ?_,?_⟩
  · have A := F.letter i
    refine ⟨C.forward.comp (A.maps.comp C.backward),
      C.left.injOn.comp (A.inj.comp C.right.injOn C.backward) (A.maps.comp C.backward),
      C.hol.comp (A.hol.comp C.inv C.backward) (A.maps.comp C.backward),?_⟩
    have image := (F.compact i).image_of_continuousOn (C.hol.continuousOn.mono A.inner)
    have sub : conjugate h k φ i '' U ⊆ h '' closure (φ i '' Ω) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨φ i (k z),subset_closure (mem_image_of_mem _ (C.backward hz)),rfl⟩
    exact (closure_minimal sub image.isClosed).trans
      ((image_mono A.inner).trans C.forward.image_subset)
  intro z hz
  obtain ⟨i,ne⟩ := F.moves _ (C.backward hz)
  refine ⟨i,fun eq => ne ?_⟩
  exact C.left.injOn ((F.letter i).maps (C.backward hz)) (C.backward hz)
    (eq.trans (C.right hz).symm)

theorem bounded_at {p : ℂ} (hp : p ∈ Ω) :
    ∃ (U : Set ℂ) (h k : ℂ → ℂ), Chart Ω U h k ∧
      Family U (conjugate h k φ) ∧ deriv h p = 1 := by
  obtain ⟨i,_⟩ := F.moves p hp
  let a := deriv (φ i) p
  have nz : a ≠ 0 := F.regular i _ hp
  let H := fun z => a⁻¹ * φ i z
  have hol : AnalyticOnNhd ℂ H Ω := fun z hz => analyticAt_const.mul ((F.letter i).hol z hz)
  have inj : InjOn H Ω := fun _ hx _ hy eq =>
    (F.letter i).inj hx hy (mul_left_cancel₀ (inv_ne_zero nz) eq)
  have C := chart F.op hol inj
  have big := (F.compact i).image (show Continuous (fun z : ℂ => a⁻¹ * z) by fun_prop)
  have bound : Bornology.IsBounded (H '' Ω) := by
    refine big.isBounded.subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨φ i z,subset_closure (mem_image_of_mem _ hz),rfl⟩
  refine ⟨_,_,_,C,F.bounded_family C bound,?_⟩
  exact ((((F.letter i).hol _ hp).differentiableAt.hasDerivAt.const_mul a⁻¹).deriv).trans
    (inv_mul_cancel₀ nz)

end RealMultipliers.OpenFamily
