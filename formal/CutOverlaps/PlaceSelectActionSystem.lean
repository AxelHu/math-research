import CutOverlaps.PlaceSelectActionLine

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

/-- Möbius generators on the actual domain. No normalization or
conditions on a choice of lifts are needed in the hypothesis. -/
def System (Ω : Set ℂ) (f : A → ℂ → ℂ) : Prop :=
  ∀ i : A, ∃ M : Mat, M.det ≠ 0 ∧ ∀ z ∈ Ω, Sends M z (f i z)

theorem system_of_fraction
    (given : ∀ i : A, ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
      ∀ z ∈ Ω, c*z+d ≠ 0 ∧ f i z = (a*z+b)/(c*z+d)) :
    System Ω f := by
  intro i
  obtain ⟨a,b,c,d,n,s⟩ := given i
  refine ⟨!![a,b;c,d],by simpa [det_fin_two] using n,?_⟩
  intro z hz
  obtain ⟨p,e⟩ := s z hz
  apply sends_iff.mpr
  simp [den,num,p,e,mul_div_cancel₀ _ p]

theorem normalize (one : M.det ≠ 0) (send : ∀ z : Ω, Sends M z (a z)) :
    ∃ N : Mat, Lift N a := by
  obtain ⟨c,e⟩ := IsAlgClosed.exists_pow_nat_eq M.det⁻¹ (n:=2) (by decide)
  have nz : c ≠ 0 := by
    intro z
    simp [z] at e
    exact one e.symm
  refine ⟨c • M,?_,?_⟩
  · rw [det_smul,Fintype.card_fin,e,inv_mul_cancel₀ one]
  intro z
  obtain ⟨d,n,h⟩ := send z
  exact ⟨c*d,mul_ne_zero nz n,by rw [smul_mulVec,h,smul_smul]⟩

theorem System.matching [Fintype A] (sys : System Ω f) (F : OpenFamily Ω f) :
    ∃ G, Match G (letters F) := by
  have all (i : A) : ∃ M, Lift M (domainLetter F i) := by
    obtain ⟨N,n,s⟩ := sys i
    exact normalize n fun z => s z z.property
  choose M lift using all
  refine ⟨Finset.univ.image M,?_,?_⟩
  · rintro _ hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_,Finset.mem_image_of_mem _ hi,lift i⟩
  rintro _ hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,Finset.mem_image_of_mem _ hi,lift i⟩

end Projective

end CutOverlaps.PlaceSelect
