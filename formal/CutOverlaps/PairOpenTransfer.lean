import CutOverlaps.PairOpenCurve
import RealMultipliers.FiniteCurve

/-! The alternatives and the stronger finite-line conclusion
transfer through a chart respecting each generator. -/

noncomputable section
open Set Function
namespace RealMultipliers.Chart

variable {Ω U : Set ℂ} {h k : ℂ → ℂ} {ι : Type*} {φ ψ : ι → ℂ → ℂ}
    (C : Chart Ω U h k) (maps : ∀ i, MapsTo (φ i) Ω Ω)
    (matchup : ∀ i, ∀ z ∈ Ω, ψ i (h z) = h (φ i z))

include C maps matchup in
theorem reverse_letters {i : ι} {y : ℂ} (hy : y ∈ U) : φ i (k y) = k (ψ i y) := by
  have eq := matchup i (k y) (C.backward hy)
  rw [C.right hy] at eq
  rw [eq,C.left (maps _ (C.backward hy))]

include maps matchup in
theorem pull_maps {Γ : Set ℂ} (inv : ∀ g ∈ range ψ, MapsTo g Γ Γ) :
    ∀ g ∈ range φ, MapsTo g (Ω ∩ h ⁻¹' Γ) (Ω ∩ h ⁻¹' Γ) := by
  rintro _ ⟨i,rfl⟩ z ⟨hz,hit⟩
  refine ⟨maps _ hz,show h (φ i z) ∈ Γ from ?_⟩
  rw [←matchup i z hz]
  exact inv _ (mem_range_self i) hit

include C maps matchup

theorem pull_invariant (curve : InvariantCurve U (range ψ)) : InvariantCurve Ω (range φ) := by
  obtain ⟨Γ,live,sub,op,reg,inv⟩ := curve
  exact ⟨Ω ∩ h ⁻¹' Γ,C.pull_nonempty live sub,inter_subset_left,C.pull_closed op,
    C.pull_regular sub reg,pull_maps maps matchup inv⟩

omit maps in
theorem pull_homothetic (hom : ConjugateHomothetic U (range ψ)) :
    ConjugateHomothetic Ω (range φ) := by
  obtain ⟨u,hol,inj,all⟩ := hom
  refine ⟨u ∘ h,hol.comp C.hol C.forward,inj.comp C.left.injOn C.forward,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,nz,b,eq⟩ := all _ (mem_range_self i)
  refine ⟨a,nz,b,fun z hz => ?_⟩
  rw [comp_apply,←matchup _ _ hz]
  exact eq _ (C.forward hz)

theorem pull_finite {u : ℂ → ℂ} (curve : FiniteLineCurve U (range ψ) u) :
    FiniteLineCurve Ω (range φ) (u ∘ h) := by
  obtain ⟨Γ,d,E,live,sub,op,reg,inv,nz,fin,eq⟩ := curve
  exact ⟨Ω ∩ h ⁻¹' Γ,d,E,C.pull_nonempty live sub,inter_subset_left,C.pull_closed op,
    C.pull_regular sub reg,pull_maps maps matchup inv,nz,fin,(C.pull_image sub u).trans eq⟩

end RealMultipliers.Chart
