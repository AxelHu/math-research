import MultiplicativeConvolutions.UniformAnalyticJet
import ResonantClocks.SlopeTaylor

/-! A nonzero Taylor coefficient is detected by successive derivatives
in individual factors. The factors in this list can repeat. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real Metric

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

open MultiplicativeConvolutions.UniformAnalyticJet

theorem initial_jet {f : X → P →L[ℝ] ℝ} {Ω : Set X} (hΩ : IsPreconnected Ω)
    (hf : AnalyticOnNhd ℝ f Ω) {x : X} (hx : x ∈ Ω) {p : P}
    (hnz : ∃ y ∈ Ω, f y p ≠ 0) :
    ∃ n : ℕ, ∃ m : Fin n → X, iteratedFDeriv ℝ n f x m p ≠ 0 := by
  let L := ContinuousLinearMap.apply ℝ ℝ p
  have h : AnalyticOnNhd ℝ (L ∘ f) Ω := fun y hy => (L.analyticAt _).comp (hf y hy)
  obtain ⟨n,hn⟩ := some_nonzero_jet hΩ h hx hnz
  refine ⟨n,?_⟩
  by_contra! hzero
  apply (norm_pos_iff.mp hn)
  rw [L.iteratedFDeriv_comp_left (hf x hx).contDiffAt le_rfl]
  exact ContinuousMultilinearMap.ext fun m => hzero m

def dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (v : X) (y : X) :=
  fderiv ℝ f y v

theorem dir_analytic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {x : X} (hf : AnalyticAt ℝ f x) (v : X) :
    AnalyticAt ℝ (dir f v) x :=
  ((ContinuousLinearMap.apply ℝ Y v).analyticAt _).comp hf.fderiv

theorem dir_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {x : X} (hf : AnalyticAt ℝ f x) (v : X) {n : ℕ} (m : Fin n → X) :
    iteratedFDeriv ℝ n (dir f v) x m = iteratedFDeriv ℝ n (fderiv ℝ f) x m v := by
  let L := ContinuousLinearMap.apply ℝ Y v
  change iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x m = _
  rw [L.iteratedFDeriv_comp_left hf.fderiv.contDiffAt le_rfl]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem drop_order {f : (∀ i, E i) → P →L[ℝ] ℝ} {x : ∀ i, E i} (hf : AnalyticAt ℝ f x)
    {p : P} {n : ℕ} {m : Fin (n+1) → ∀ i, E i}
    (hne : iteratedFDeriv ℝ (n+1) f x m p ≠ 0) :
    ∃ (i : I) (v : E i), iteratedFDeriv ℝ n (dir f (Pi.single i v)) x (Fin.init m) p ≠ 0 := by
  by_contra! h
  rw [iteratedFDeriv_succ_apply_right] at hne
  let L := iteratedFDeriv ℝ n (fderiv ℝ f) x (Fin.init m)
  let v := m (Fin.last n)
  change L v p ≠ 0 at hne
  apply hne
  have hu : L v = ∑ i, L (Pi.single i (v i)) := by rw [← map_sum,Finset.univ_sum_single]
  rw [hu,ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hh := h i (v i)
  rw [dir_jet hf] at hh
  exact hh

end ResonantClocks.Sublevel
