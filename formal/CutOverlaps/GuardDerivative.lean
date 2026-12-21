import CutOverlaps.AnchorDomains

/-! Disclose words with an unusually small derivative as well.
The additional charge can be absorbed in any positive allowance. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Cells Decision TestGeometry Anchor

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

def kept (g : A → 𝕜 → 𝕜) (z : 𝕜) (a : ℝ) (n : ℕ) :=
  {x : Path A | tolerance (a*n) ≤ ‖deriv (composeMaps g n x) z‖}

omit [Nonempty A] in
theorem stable (g : A → 𝕜 → 𝕜) (z : 𝕜) (a : ℝ) (n : ℕ) :
    Stable (words A n) (kept g z a n) := by
  intro x hx y hit
  simp only [kept,mem_setOf_eq] at hx ⊢
  rwa [maps_agree g n (show block 0 n y = block 0 n x from hit)]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

omit [Fintype K] in
include d in
theorem typical (z : I) {a ε : ℝ} (lt : s.lyapunov p < a) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, p.law.real (kept g z a n)ᶜ ≤ ε := by
  have live : I.Nonempty := ⟨_,z.property⟩
  obtain ⟨c,above,ca⟩ := exists_between lt
  obtain ⟨v,cv,va⟩ := exists_between ca
  have nn (x : Path A) : 0 ≤ s.speed x :=
    (bits_nonneg d.small.1.le d.small.2.le).trans (s.speed_range d live (Subset.refl _) x).1
  obtain ⟨B,_,price,k,all⟩ := Drift.uniform_upper (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live (Subset.refl _) p) nn above pos
  filter_upwards [Signal.line cv (k:ℝ),Anchor.absorb va d.maximum] with n room small
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans price
  intro x hx
  have high : Drift.total (shift 1) s.speed n x ≤ v*n := by
    linarith only [all x hx n,room]
  rw [s.exact_sum d live (Subset.refl _)] at high
  have hz := (s.point (shift n x)).property
  have pp := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n x hz))
    (pow_nonneg (zero_le_one.trans d.big) n)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le d.large)
  exact small.trans ((Presentation.derivative_reverse pp high).trans
    (d.derivatives n x z.property hz).upper)

def literal (g : A → 𝕜 → 𝕜) (z : 𝕜) (a : ℝ) (n : ℕ) :=
  emergency (stable g z a n)

omit [Fintype K] in
include d in
theorem cheap (z : I) {a ε : ℝ} (lt : s.lyapunov p < a) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, entropyOf p (literal g z a n) ≤ ε*n := by
  let B := Grid.symbolBits (Fintype.card A)
  have nn : 0 ≤ B := div_nonneg (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) log_two_pos.le
  let η := ε/(B+1)
  have live : 0 < η := by unfold η; positivity
  have low : η*B < ε := by
    have eq : η*(B+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,live]
  filter_upwards [typical s d p z lt live,Signal.line low 1] with n small bound
  refine (emergency_cost p (stable g z a n)).trans ?_
  have paid := mul_le_mul_of_nonneg_right small (mul_nonneg (Nat.cast_nonneg n) nn)
  unfold B at bound paid
  linarith only [bound,paid]

end CutOverlaps.Guarded
