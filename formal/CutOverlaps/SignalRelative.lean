import CutOverlaps.SignalVisiblePrice

/-! Relative precision replaces all information hypotheses at
the finite sites. There is no bound on the number of grid
values in an observation or on the resolution of that grid. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Signal

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

def Relative (S : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (a β b τ : ℝ) (q : ∀ n, Copies p.law (words A n) (Fin m))
      (O : ℕ → Fin m → Cells (Path A)) (R : ℕ → Cells (Path A)),
    0 < a ∧ 0 < β ∧ 0 < τ ∧ s.lyapunov p + τ*(s.lyapunov p+1) < b ∧
    (∀ i, FamilyAC p.law (fun n => (q n).site i)) ∧
    ∀ᶠ n : ℕ in atTop,
      (words A n).refines (R n) ∧ Accurate r.inner n (R n) (tolerance (b*n)) ∧
      entropyOf p (R n) ≤ (S+η)*n ∧
      (∀ i, s.visible n (linearLevel τ n) (O n i)) ∧
      (q n).Stages (O n) (R n) (multiply r.inner n) (tolerance (b*n))
        (period (L*n)) (tolerance (a*n)) β (tolerance (a*n))

include d live sub in
theorem relative_source {S : ℝ} (h : s.Relative p S) :
    Source r.inner p S := by
  intro L hl η pos
  obtain ⟨m,a,β,b,τ,q,O,R,ha,hβ,hτ,budget,ac,ready⟩ := h L hl η pos
  have speed := s.lyapunov_positive d live sub p
  have pb : 0 < b := lt_trans (by positivity) budget
  refine ⟨m,a,β,q,O,R,ha,hβ,ac,?_,?_⟩
  · intro i
    exact s.visible_price d live sub p hτ budget (ready.mono fun _ hn => hn.1)
      (ready.mono fun _ hn => hn.2.1) (ready.mono fun _ hn => hn.2.2.2.1 i)
  filter_upwards [ready] with n hn
  have upper : tolerance (b*n) ≤ 1 :=
    (tolerance_anti (show 0 ≤ b*n by positivity)).trans_eq (by simp [tolerance])
  exact ⟨_,hn.1,(tolerance_pos _).le,upper,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩

include d live sub in
theorem relative_ordinary {S : ℝ} (h : s.Relative p S) :
    OrdinaryReports r.inner p S := (s.relative_source d live sub p h).ordinary

end CutOverlaps.Phase.Presentation
