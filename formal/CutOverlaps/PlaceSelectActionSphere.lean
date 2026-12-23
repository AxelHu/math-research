import CutOverlaps.PlaceSelectActionLine
import RealMultipliers.Affine

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

/-- A common fixed line is either at infinity or at a finite point. -/
theorem sphere (det : ∀ M ∈ G, M.det = 1) (bad : ¬ Irreducible G) :
    (∀ M ∈ G, M 1 0 = 0) ∨ ∃ c, ∀ M ∈ G, Sends M c c := by
  obtain ⟨v,n,fix⟩ := not_not.mp bad
  by_cases h : v 1 = 0
  · left
    have z : v 0 ≠ 0 := by
      intro e
      apply n
      funext i
      fin_cases i <;> assumption
    intro M m
    obtain ⟨a,t⟩ := fix M m
    have q := congrFun t 1
    simpa [vecEntry,h,z] using q
  right
  let c := v 0/v 1
  have eq : v = v 1 • ray c := by
    funext i
    fin_cases i <;> simp [ray,c,mul_div_cancel₀ _ h]
  refine ⟨c,?_⟩
  intro M m
  obtain ⟨a,t⟩ := fix M m
  have nz : a ≠ 0 := by
    have k := eig_iff.mpr ⟨v,n,t⟩
    intro e
    simp [e,det _ m] at k
  refine ⟨a,nz,smul_right_injective _ h ?_⟩
  dsimp only
  rw [←mulVec_smul,←eq,t,smul_comm (v 1),←eq]

theorem invert_point {c : ℂ} (one : M.det = 1) (p : Sends M c c) (s : Sends M x y)
    (nx : x ≠ c) (ny : y ≠ c) :
    (y-c)⁻¹ = den M c^2 * (x-c)⁻¹ + M 1 0 * den M c := by
  have u := (sends_iff.mp s).2
  have v := (sends_iff.mp p).2
  have t : den M x * den M c * (y-c) = x-c := by
    rw [det_fin_two] at one
    unfold num den at *
    linear_combination (x-c)*one - (M 1 0*c + M 1 1)*u + (M 1 0*x + M 1 1)*v
  have step : den M x = den M c + M 1 0*(x-c) := by unfold den; ring
  rw [step] at t
  field_simp [sub_ne_zero.mpr nx,sub_ne_zero.mpr ny]
  linear_combination -t

end Projective

end CutOverlaps.PlaceSelect
