import CutOverlaps.AnchorBill

/-! Classify a spelling by the derivative of its product at
one fixed anchor. The atypical mass vanishes for every fixed
threshold slope below the Lyapunov speed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

def tame (g : A → 𝕜 → 𝕜) (z : 𝕜) (a : ℝ) (n : ℕ) :=
  {x : Path A | ‖deriv (composeMaps g n x) z‖ ≤ tolerance (a*n)}

omit [Nonempty A] in
theorem tame_stable (g : A → 𝕜 → 𝕜) (z : 𝕜) (a : ℝ) (n : ℕ) :
    Stable (words A n) (tame g z a n) := by
  intro x hx y hit
  simp only [tame,mem_setOf_eq] at hx ⊢
  rwa [maps_agree g n (show block 0 n y = block 0 n x from hit)]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

omit [Fintype K] in
include d in
theorem typical (z : I) {a ε : ℝ} (nn : 0 ≤ a) (lt : a < s.lyapunov p) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, p.law.real (tame g z a n)ᶜ ≤ ε := by
  have live : I.Nonempty := ⟨_,z.property⟩
  obtain ⟨c,less,below⟩ := exists_between lt
  obtain ⟨B,_,price,k,all⟩ := Drift.uniform_lower (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live (Subset.refl _) p)
    (fun x => (s.speed_range d live (Subset.refl _) x).2) below pos
  filter_upwards [Signal.line less (1+bits (1/(2*d.maximum))+k)] with n small
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans price
  intro x hx
  have low : (Signal.linearLevel a n:ℝ)+bits (1/(2*d.maximum)) ≤
      Drift.total (shift 1) s.speed n x := by
    linarith only [all x hx n,small,Signal.upper nn n]
  rw [s.exact_sum d live (Subset.refl _)] at low
  have hz := (s.point (shift n x)).property
  have pp := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n x hz))
    (pow_nonneg (zero_le_one.trans d.big) n)
  have bound := Presentation.derivative_test (zero_lt_one.trans_le d.large) pp low
  exact ((d.derivatives n x hz z.property).upper.trans bound).trans
    ((half_le_self (period_pos _).le).trans (tolerance_anti (Signal.lower a n)))

end CutOverlaps.Anchor
