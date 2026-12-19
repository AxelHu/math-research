import MultiplicativeConvolutions.CompactTaylorCoefficients

/-! Nonvanishing of the actual Taylor coefficient norm depends only on
local analyticity at each base point, not on a global extension. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalTaylorCoefficients
open Finset Set MvPolynomial
open MultiplicativeConvolutions.MultilinearTaylorPolynomial
open MultiplicativeConvolutions.PolynomialPerturbation
open MultiplicativeConvolutions.UniformAnalyticJet
open MultiplicativeConvolutions.CompactTaylorCoefficients

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem local_taylorPoly_ne_zero_of_jet (f : (I→ℝ)→ℝ) {M n : ℕ} (x : I→ℝ)
    (h : AnalyticAt ℝ f x) (hMN : n≤M) (hD : iteratedFDeriv ℝ n f x≠0) :
    taylorPoly f M x≠0 := by
  intro hz
  have H := taylorPoly_component f M x n hMN
  rw [hz,map_zero] at H
  have hnz : (MvPolynomial.C ((n.factorial:ℝ)⁻¹) : MvPolynomial I ℝ)≠0 := by
    exact MvPolynomial.C_ne_zero.mpr (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
  have Hpoly := (mul_eq_zero.mp H.symm).resolve_left hnz
  exact hD (symmetric_diagonal_poly_injective_zero _ (fun v σ=>h.contDiffAt.iteratedFDeriv_comp_perm v σ) Hpoly)

theorem local_nonvanishing_taylorCoefficients {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : Z→(I→ℝ)→ℝ) (x : Z→(I→ℝ)) (M : ℕ) (hA : ∀ z,AnalyticAt ℝ (f z) (x z))
    (hD : ∀ n≤M,Continuous (fun z=>iteratedFDeriv ℝ n (f z) (x z)))
    (hJet : ∀ z,∃ n≤M,iteratedFDeriv ℝ n (f z) (x z)≠0) :
    ∃ a : ℝ,0<a ∧ ∀ z,a≤‖taylorCoefficients (f z) M (x z)‖ := by
  have hp (z : Z) : 0<‖taylorCoefficients (f z) M (x z)‖ := by
    apply norm_pos_iff.mpr
    intro h0
    obtain ⟨n,hn,hN⟩ := hJet z
    apply local_taylorPoly_ne_zero_of_jet (f z) (x z) (hA z) hn hN
    rw [←poly_taylorCoefficients,h0]
    simp [poly]
  obtain ⟨_,a,ha,H⟩ := compact_uniform_nonzero_order
    (fun _ z=>‖taylorCoefficients (f z) M (x z)‖)
    (fun _=>(continuous_taylorCoefficients f x M hD).norm)
    (fun z=>⟨0,hp z⟩)
  exact ⟨a,ha,fun z=>let ⟨_,_,hz⟩ := H z; hz⟩


end MultiplicativeConvolutions.LocalTaylorCoefficients
