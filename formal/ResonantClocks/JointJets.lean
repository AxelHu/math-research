import ResonantClocks.DirectionalJets

/-! Differentiate the analytic family in a source direction, leaving
its parameter fixed. No linearity in the parameter is needed. -/
noncomputable section
namespace ResonantClocks.Joint

open Filter Topology Sublevel
variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {x : X} {f : P × X → ℝ}

def slice (f : P × X → ℝ) (p : P) (x : X) : ℝ := f (p,x)

theorem analytic_slice (h : AnalyticAt ℝ f (p,x)) : AnalyticAt ℝ (slice f p) x := by
  have ha : AnalyticAt ℝ (fun y : X => (p,y)) x := analyticAt_const.prod analyticAt_id
  exact h.comp ha

theorem dir_slice (h : AnalyticAt ℝ f (p,x)) (v : X) :
    slice (dir f (0,v)) p =ᶠ[𝓝 x] dir (slice f p) v := by
  have hu : ContinuousAt (fun y : X => (p,y)) x :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hu.eventually h.eventually_analyticAt] with y hy
  have hd : HasFDerivAt (slice f p)
      ((fderiv ℝ f (p,y)).comp (ContinuousLinearMap.inr ℝ P X)) y :=
    hy.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)
  change fderiv ℝ f (p,y) (0,v) = fderiv ℝ (slice f p) y v
  rw [hd.fderiv]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem drop {x : ∀ i, E i} {f : P × (∀ i, E i) → ℝ} (h : AnalyticAt ℝ f (p,x))
    {n : ℕ} {m : Fin (n+1) → ∀ i, E i}
    (hne : iteratedFDeriv ℝ (n+1) (slice f p) x m ≠ 0) :
    ∃ (i : I) (v : E i), iteratedFDeriv ℝ n
      (slice (dir f (0,Pi.single i v)) p) x (Fin.init m) ≠ 0 := by
  by_contra! hz
  rw [iteratedFDeriv_succ_apply_right] at hne
  let L := iteratedFDeriv ℝ n (fderiv ℝ (slice f p)) x (Fin.init m)
  let v := m (Fin.last n)
  change L v ≠ 0 at hne
  apply hne
  have hv : L v = ∑ i, L (Pi.single i (v i)) := by rw [← map_sum,Finset.univ_sum_single]
  rw [hv]
  apply Finset.sum_eq_zero
  intro i _
  have hh := hz i (v i)
  have he := ((dir_slice h (Pi.single i (v i))).iteratedFDeriv ℝ n).eq_of_nhds
  rw [he,dir_jet (analytic_slice h)] at hh
  exact hh

end ResonantClocks.Joint
