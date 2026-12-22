import CutOverlaps.HistorySourceDerivative

/-! This one-step Lyapunov exponent can involve both signs
pointwise. Compact containment controls absolute values, and
stationarity identifies the integral for the blocked system. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

def originalExponent [MeasurableSpace A] (φ : A → ℂ → ℂ) (o : ℂ) (p : Process A) : ℝ :=
  ∫ x, originalSpeed φ o x ∂p.law

theorem speed_bound [Finite A] (family : RealMultipliers.OpenFamily Δ φ)
    (compact : IsCompact K) (sub : K ⊆ Δ) :
    ∃ M : ℝ, ∀ i, ∀ z ∈ K, ‖bits ‖deriv (φ i) z‖‖ ≤ M := by
  let f := fun i z => bits ‖deriv (φ i) z‖
  have cont (i : A) : ContinuousOn (f i) K := by
    have h : ContinuousOn (deriv (φ i)) K := ((family.letter i).hol.deriv.continuousOn.mono sub)
    exact (h.norm.log fun z hz => norm_ne_zero_iff.mpr (family.regular i z (sub hz))).neg.div_const _
  have union := isCompact_iUnion (fun i => compact.image_of_continuousOn (cont i))
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp union.isBounded
  exact ⟨M,fun i z hz => hM _ (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz⟩)⟩

variable [MeasurableSpace A] [Fintype A] [Nonempty A] {o : ℂ}
    {D : Type*} (r : Realized (product φ : Word A L → ℂ → ℂ) K D)
    (family : RealMultipliers.OpenFamily Δ φ) (sub : K ⊆ Δ) (pos : 0 < L) (ho : o ∈ Δ)
    [MeasurableSingletonClass A]

include family sub pos ho r in
theorem source_integrable (compact : IsCompact K) (p : Process A) :
    Integrable (originalSpeed φ o) p.law := by
  let m : ℂ × A → ℂ := fun z => deriv (φ z.2) z.1
  have hm : Measurable m := measurable_from_prod_countable_left fun a => measurable_deriv (φ a)
  have tail := (coding_measurable r family sub pos ho).comp (measurable_shift 1)
  have data := hm.comp (tail.prodMk (measurable_pi_apply 0))
  have meas : Measurable (originalSpeed φ o) := data.norm.log.neg.div_const _
  obtain ⟨M,hM⟩ := speed_bound family compact sub
  exact Integrable.of_bound meas.aestronglyMeasurable M <| ae_of_all _ fun x =>
    hM _ _ (coding_mem r family sub pos ho (shift 1 x))

include family sub pos ho in
theorem grouped_exponent (compact : IsCompact K) (p : Process A) :
    r.observation.lyapunov (p.blocked L) = L * originalExponent φ o p := by
  have hi := source_integrable r family sub pos ho compact p
  change (∫ y, r.observation.speed y ∂p.law.map (groupWords L)) = _
  rw [integral_map (group_measurable L).aemeasurable
    r.observation.measurable_speed.aestronglyMeasurable]
  simp only [grouped_speed r family sub pos ho]
  have it (j : ℕ) : Integrable (fun x => originalSpeed φ o (shift j x)) p.law :=
    (shift_preserving p j).integrable_comp_of_integrable hi
  rw [integral_finset_sum (Finset.range L) (fun j _ => it j)]
  simp only [mean_preserved (shift_preserving p _) hi,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,originalExponent]

end CutOverlaps.History
