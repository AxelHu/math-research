import MultiplicativeConvolutions.UniformAnalyticJet
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! In a finite list of linearly independent real analytic functions,
the coefficient unit sphere is compact. The jet bounds therefore need
neither a chosen jet order nor any lower-bound assumption on derivatives. -/
noncomputable section
namespace MultiplicativeConvolutions.AnalyticBasisJets
open Set Metric Filter Topology Finset
open MultiplicativeConvolutions.UniformAnalyticJet

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

def combination (g : J→E→ℝ) (a : J→ℝ) (x : E) : ℝ := ∑ j,a j*g j x

theorem analytic_combination {Ω : Set E} (g : J→E→ℝ) (h : ∀ j,AnalyticOnNhd ℝ (g j) Ω)
    (a : J→ℝ) : AnalyticOnNhd ℝ (combination g a) Ω := by
  classical
  intro x hx
  unfold combination
  have H (S : Finset J) : AnalyticAt ℝ (fun z=>∑ j∈S,a j*g j z) x := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (analyticAt_const (v:=(0:ℝ)) (x:=x))
    | insert j S hj ih =>
      simpa only [Finset.sum_insert hj] using ((analyticAt_const (v:=a j) (x:=x)).mul (h j x hx)).add ih
  exact H Finset.univ

theorem derivative_combination {Ω : Set E} (g : J→E→ℝ) (h : ∀ j,AnalyticOnNhd ℝ (g j) Ω)
    (a : J→ℝ) (n : ℕ) {x : E} (hx : x∈Ω) :
    iteratedFDeriv ℝ n (combination g a) x=∑ j,a j • iteratedFDeriv ℝ n (g j) x := by
  have hD (j : J) : ContDiffAt ℝ n (g j) x := (h j x hx).contDiffAt.of_le le_top
  change iteratedFDeriv ℝ n (fun z=>∑ j∈Finset.univ,a j • g j z) x=_
  rw [iteratedFDeriv_fun_sum_apply (fun j _=>(hD j).const_smul (a j))]
  exact Finset.sum_congr rfl fun j _=>iteratedFDeriv_const_smul_apply' (a:=a j) (hD j)

theorem compact_basis_jet_bounds {Ω K : Set E} (hΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (g : J→E→ℝ) (hA : ∀ j,AnalyticOnNhd ℝ (g j) Ω)
    (hInd : ∀ a : J→ℝ,‖a‖=1 → ∃ x∈Ω,combination g a x≠0) :
    ∃ N : ℕ,∃ δ : ℝ,0<δ ∧ ∀ (a : J→ℝ),‖a‖=1 → ∀ x∈K,
      ∃ n≤N,δ≤‖iteratedFDeriv ℝ n (combination g a) x‖ := by
  let P := Metric.sphere (0:J→ℝ) 1
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (a : P) := combination g a.1
  have hNorm (a : P) : ‖(a:J→ℝ)‖=1 := by
    exact mem_sphere_zero_iff_norm.mp a.2
  have hCont (n : ℕ) : Continuous (fun z : P×K=>‖iteratedFDeriv ℝ n (f z.1) z.2‖) := by
    have hR (j : J) : Continuous (fun x : K=>iteratedFDeriv ℝ n (g j) x.1) :=
      continuousOn_iff_continuous_restrict.mp (((hA j).iteratedFDeriv n).continuousOn.mono hKΩ)
    have hf : (fun z : P×K=>iteratedFDeriv ℝ n (f z.1) z.2)=
        (fun z : P×K=>∑ j,(z.1.1 j) • iteratedFDeriv ℝ n (g j) z.2) := by
      funext z
      exact derivative_combination g hA z.1.1 n (hKΩ z.2.2)
    change Continuous (norm ∘ (fun z : P×K=>iteratedFDeriv ℝ n (f z.1) z.2))
    rw [hf]
    apply Continuous.norm
    refine continuous_finset_sum _ fun j _=>?_
    exact (((continuous_apply j).comp continuous_subtype_val).comp continuous_fst).smul
      ((hR j).comp continuous_snd)
  obtain ⟨N,δ,hδ,H⟩ := uniform_analytic_derivatives hΩ hK hKΩ f
    (fun p=>analytic_combination g hA p.1) (fun p=>hInd p.1 (hNorm p)) hCont
  exact ⟨N,δ,hδ,fun a ha x hx=>H ⟨a,by simpa [P] using ha⟩ x hx⟩


end MultiplicativeConvolutions.AnalyticBasisJets
