import SliceOscillations.Orbit

/-! Each tuple of angular shifts admits a product neighbourhood on
which the predicted coordinates are simultaneously small. The tested angle is free. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.ZeroBoxes

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.VanishingWindows

variable {d : ℕ}

def model (t : Fin d → Torus) (x : Torus) :=
  (e x,fun j => Angles.phase (x + t j))

theorem dense (t : Fin d → Torus) :
    ∀ᶠ x : Torus in residual Torus, ∀ j, Tendsto Angles.phase (𝓝 (x+t j)) (𝓝 0) := by
  have h : ∀ᶠ x : Torus in residual Torus, ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Tendsto Angles.phase (𝓝 (x+t j)) (𝓝 0) := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    let f := Homeomorph.addRight (t j)
    exact (tendsto_residual_of_isOpenMap f.continuous f.isOpenMap).eventually
      Spectrum.Residual.zero
  filter_upwards [h] with x a j
  exact a j (Finset.mem_univ j)

theorem approaches {t : Fin d → Torus} {x : Torus}
    (h : ∀ j, Tendsto Angles.phase (𝓝 (x+t j)) (𝓝 0)) :
    Tendsto (fun p : (Fin d → Torus) × Torus => model p.1 p.2)
      (𝓝 (t,x)) (𝓝 (e x,0)) := by
  refine (e.continuous.comp continuous_snd).continuousAt.tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => ?_)
  exact (h j).comp (continuous_snd.add
    ((continuous_apply j).comp continuous_fst)).continuousAt.tendsto

theorem box (t : Fin d → Torus) (u : Circle) {ε : ℝ} (p : 0 < ε) :
    ∃ S ∈ 𝓝 t, ∃ U : Set Torus, IsOpen U ∧ U.Nonempty ∧
      ∀ s ∈ S, ∀ y ∈ U, 1/2 ≤ bump u ε (model s y) := by
  obtain ⟨x,q,r⟩ := (dense_of_mem_residual (dense t)).exists_mem_open
    (isOpen_ball.preimage e.continuous)
    ⟨e.symm u,show e (e.symm u) ∈ ball u (ε/2) by
      rw [e.apply_symm_apply]; exact mem_ball_self (half_pos p)⟩
  have b : dist (e x,(0:Fin d → ℝ)) (u,0) < ε/2 := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact r
  have h := approaches (t := t) (x := x) q
  obtain ⟨S,U,c,m,v,w,a⟩ := mem_nhds_prod_iff'.mp
    (h (isOpen_ball.mem_nhds (mem_ball.mpr b)))
  refine ⟨S,c.mem_nhds m,U,v,⟨x,w⟩,fun s hs y hy => ?_⟩
  have z : dist (model s y) (u,0) < ε/2 := a (show (s,y) ∈ S ×ˢ U from ⟨hs,hy⟩)
  apply le_max_of_le_right
  have j : dist (model s y) (u,0) / ε ≤ 1/2 :=
    (div_le_iff₀ p).mpr (by linarith)
  linarith

end SliceOscillations.Visits.ZeroBoxes
