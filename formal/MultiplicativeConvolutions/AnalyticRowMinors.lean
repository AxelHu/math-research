import MultiplicativeConvolutions.ActualRowMinors
import Mathlib.Analysis.Analytic.Linear

/-! The original augmented minors are finite linear combinations of
analytic cofactors, with a uniform compact-set linear bound for
distance from the row span. -/
noncomputable section
namespace MultiplicativeConvolutions.AnalyticRowMinors
open Set Finset Matrix
open MultiplicativeConvolutions.ActualRowMinors
open scoped Matrix

variable {I X : Type*} {r : ℕ}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem analyticOnNhd_matrix_det {D : Type*} [Fintype D] [DecidableEq D] {Ω : Set X}
    (A : X→Matrix D D ℝ) (hA : ∀ i j, AnalyticOnNhd ℝ (fun x=>A x i j) Ω) :
    AnalyticOnNhd ℝ (fun x=>(A x).det) Ω := by
  simp only [Matrix.det_apply']
  refine Finset.univ.analyticOnNhd_fun_sum (fun σ _=>?_ )
  apply analyticOnNhd_const.mul
  exact Finset.univ.analyticOnNhd_fun_prod (fun i _=>hA (σ i) i)

theorem analytic_cofactor {Ω : Set X} (A : X→Matrix (Fin r) I ℝ)
    (hA : ∀ i j,AnalyticOnNhd ℝ (fun x=>A x i j) Ω) (e : Fin (r+1)→I) (j : Fin (r+1)) :
    AnalyticOnNhd ℝ (fun x=> cofactor (A x) e j) Ω :=
  analyticOnNhd_const.mul (analyticOnNhd_matrix_det _ (fun u v=>hA u (e (j.succAbove v))))

theorem continuous_minor_in_direction (A : Matrix (Fin r) I ℝ) [Fintype I]
    (e : Fin (r+1)→I) : Continuous (minor A e) := by
  have H : Continuous (fun v : I→ℝ=>∑ j,v (e j)*cofactor A e j) :=
    continuous_finset_sum _ (fun j _=>(continuous_apply (e j)).mul continuous_const)
  simpa only [←minor_cofactor_expansion] using H

theorem compact_minor_distance_bound [Fintype I] {Ω K : Set X}
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (A : X→Matrix (Fin r) I ℝ) (hA : ∀ i j,AnalyticOnNhd ℝ (fun x=>A x i j) Ω) :
    ∃ C : ℝ,0<C ∧ ∀ x∈K,∀ (e : Fin (r+1)→I) (v w : I→ℝ),
      w∈Submodule.span ℝ (Set.range (A x).row) →
      |minor (A x) e v|≤C*‖v-w‖ := by
  classical
  have hB (p : (Fin (r+1)→I)×Fin (r+1)) :
      ∃ C : ℝ, ∀ x∈K,|cofactor (A x) p.1 p.2|≤C := by
    obtain ⟨C,hC⟩ := hK.bddAbove_image (((analytic_cofactor A hA p.1 p.2).continuousOn.mono hKΩ).abs)
    exact ⟨C,fun x hx=>hC ⟨x,hx,rfl⟩⟩
  choose C hC using hB
  let D := 1+ ∑ p,max (C p) 0
  have hD : 0<D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun _ _=>le_max_right _ _))
  have hC' (p : (Fin (r+1)→I)×Fin (r+1)) : C p≤D := by
    have H := Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>le_max_right (C j) 0) (Finset.mem_univ p)
    exact (le_max_left _ _).trans (H.trans (by dsimp [D]; linarith))
  let L := (r+1:ℝ)*D
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  intro x hx e v w hw
  have hE : minor (A x) e v=minor (A x) e (v-w) := by
    change (minorLinear (A x) e) v=(minorLinear (A x) e) (v-w)
    rw [map_sub,show (minorLinear (A x) e) w=0 from minor_zero_on_row_span _ _ hw,sub_zero]
  rw [hE,minor_cofactor_expansion]
  calc
    _ ≤ ∑ j, |(v-w) (e j)*cofactor (A x) e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (r+1), ‖v-w‖*D := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (v-w) (e j)) ((hC (e,j) x hx).trans (hC' (e,j)))
        (abs_nonneg _) (norm_nonneg _)
    _ = L*‖v-w‖ := by simp [L]; ring

end MultiplicativeConvolutions.AnalyticRowMinors
