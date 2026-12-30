module

public import FourSupport.Faithful

@[expose] public section

/-!
# One-site spectral blocks of a perfect tensor strategy

The same observables and initial vector work at all sites. At each site
every positive eigenvalue gives its own normalized winning vector and
invariant space. No common choice of a projected vector across different
sites is required.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Module.End
open scoped BigOperators

variable {X G : Type*} [Fintype X] [DecidableEq X] [AddCommGroup G]
    {D : Diagonal G} {s : G × G → Angle}
    {A : I → G → Operator X} {ψ : Space (I → X)}

theorem Wins.at_product (hw : Wins D s A ψ) (z : G × G) :
    atPlayer 0 (A 0 (D.questions 0 z)) (atPlayer 1 (A 1 (D.questions 1 z))
      (atPlayer 2 (A 2 (D.questions 2 z)) (atPlayer 3 (A 3 (D.questions 3 z)) ψ))) =
      cis (s z) • ψ :=
  (FourReverse.at_product (fun j => A j (D.questions j z)) ψ).trans (hw z)

theorem Wins.success (hw : Wins D s A ψ)
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hψ : ‖ψ‖ = 1) (z : G × G) :
    (∑ o : I → Bool with (∏ i, sign (o i)) = cis (s z),
      probability (fun j => A j (D.questions j z)) ψ o) = 1 :=
  FourGame.success _ (fun j => (hA j _).1) (fun j => (hA j _).2) hψ (hw z)

variable [Finite G]

theorem cut_unit (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hw : Wins D s A ψ) (i : I) (r : ℝ) (hr : 0 < r)
    (he : HasEigenvalue (reduced i ψ) (r : ℂ)) :
    let E := eigenspace (reduced i ψ) (r : ℂ)
    let v := projected E i ψ
    let φ := (‖v‖ : ℂ)⁻¹ • v
    let S := blockOrbit E i ψ
    ‖v‖^2 = r * (Module.finrank ℂ E : ℝ) ∧
    ‖φ‖ = 1 ∧ Wins D s A φ ∧ φ ∈ S ∧
    (∀ a, ∀ u ∈ S, atPlayer i (A i a) u ∈ S) ∧
    Module.finrank ℂ S = Module.finrank ℂ E ^ 2 := by
  obtain ⟨hne,hwin,hm,hstable,_⟩ := cut A ψ hA hw i r hr he
  refine ⟨weight i ψ r,norm_smul_inv_norm (𝕜 := ℂ) hne,?_,
    Submodule.smul_mem _ _ hm,hstable,block_dim_eq i ψ r hr.ne'⟩
  intro z
  rw [map_smul,hwin z,smul_comm]

theorem perfect_blocks (hp : PerfectFor X D.questions fun z => cis (s z)) :
    ∃ (A : I → G → Operator X) (ψ : Space (I → X)),
      ‖ψ‖ = 1 ∧ (∀ j a, (A j a).IsSymmetric ∧ Function.Involutive (A j a)) ∧
      Wins D s A ψ ∧ ∀ i,
        (∃ r : ℝ, 0 < r ∧ HasEigenvalue (reduced i ψ) (r : ℂ)) ∧
        ∀ r : ℝ, 0 < r → HasEigenvalue (reduced i ψ) (r : ℂ) →
          ∃ (φ : Space (I → X)) (S : Submodule ℂ (Space (I → X))),
            ‖φ‖ = 1 ∧ Wins D s A φ ∧ φ ∈ S ∧
            (∀ a, ∀ v ∈ S, atPlayer i (A i a) v ∈ S) ∧
            Module.finrank ℂ S =
              Module.finrank ℂ (eigenspace (reduced i ψ) (r : ℂ)) ^ 2 := by
  obtain ⟨_,A,ψ,hψ,hA,hw⟩ := hp
  have hw' : Wins D s A ψ := fun z => (hw z).1
  have hn : ψ ≠ 0 := norm_ne_zero_iff.mp (hψ.trans_ne one_ne_zero)
  refine ⟨A,ψ,hψ,hA,hw',fun i => ⟨positive_eigenvalue i ψ hn,?_⟩⟩
  intro r hr he
  exact ⟨_,_,(cut_unit hA hw' i r hr he).2⟩

end FourSupport
