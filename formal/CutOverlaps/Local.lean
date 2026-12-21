import CutOverlaps.Smoothing

/-!
# Resampling from a local prediction

All conditional probabilities in the estimate are genuine conditional
expectations. The only approximation input concerns one symbol given
the full exterior, compared to a row depending on a finite context.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {V : Ω → β} {T : Ω → Ω}

structure View (m e m₀ : MeasurableSpace Ω) (T : Ω → Ω)
    (X : Ω → α) (V : Ω → β) : Prop where
  part : m ≤ e
  full : e ≤ m₀
  inc : m ≤ MeasurableSpace.comap T m
  reveal : ∀ a, MeasurableSet[MeasurableSpace.comap T m] {x | X x = a}
  visible : ∀ i v, MeasurableSet[m] {x | V (T^[i] x) = v}

lemma View.symbol (h : View m e m₀ T X V) (ht : Measurable T) (a : α) :
    MeasurableSet {x | X x = a} :=
  ((MeasurableSpace.comap_mono (h.part.trans h.full)).trans
    (measurable_iff_comap_le.mp ht)) _ (h.reveal a)

lemma View.local_row [Fintype β] (h : View m e m₀ T X V) (l : β → ℝ) :
    Measurable[m] (fun x => l (V x)) := by
  letI : MeasurableSpace Ω := m
  letI : MeasurableSpace β := ⊤
  have mv : Measurable[m] V := measurable_to_countable fun y => h.visible 0 (V y)
  exact (measurable_from_top (f := l)).comp mv

variable [Fintype α] [DecidableEq α] [Fintype β]

lemma View.resampling (h : View m e m₀ T X V) (hT : MeasurePreserving T μ μ)
    {L : β → α → ℝ} (ln : ∀ v a, 0 ≤ L v a) (ls : ∀ v, ∑ a, L v a = 1)
    {q : α → ℝ} (qn : ∀ a, 0 ≤ q a) (qs : ∑ a, q a = 1)
    {l K c r δ : ℝ} (hl : 0 < l) (sl : l ≤ 1) (hk : 0 ≤ K)
    (large : ∀ a, 1+l ≤ K*(l*q a)) (hc : 0 < c) (hd : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {B : Set Ω} (mb : MeasurableSet B) (floor : ∀ x ∉ B, ∀ a, 2*δ*q a ≤ L (V x) a) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ (l+K*totalError μ e X (fun a x => L (V x) a))/c + 4*μ.real B ∧
      AllTests μ T X V G q r c := by
  let u := fun a x => L (V x) a
  let p := fun v a => blend l (q a) (L v a)
  let f := chargeRow μ m X u l K
  have mu (a : α) : Measurable[m] (u a) := h.local_row fun v => L v a
  have iu (a : α) : Integrable (u a) μ := by
    refine Integrable.of_bound ((mu a).mono (h.part.trans h.full) le_rfl).aestronglyMeasurable
      1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (ln _ _),← ls (V x)]
    exact single_le_sum (fun b _ => ln (V x) b) (mem_univ a)
  obtain ⟨mf,fi,fn,ea⟩ := charge_properties (X := X) h.part h.full mu iu hl hk
  have bound (a : α) : ∀ᵐ x ∂μ, μ[letter X a | m] x ≤
        Real.exp (f x) * p (V x) a := by
    filter_upwards with x
    exact blend_estimate hl (qn a) (ln _ _) hk (large a)
      (single_le_sum (f := fun b => |μ[letter X b | m] x - u b x|)
        (fun _ _ => abs_nonneg _) (mem_univ a))
  have vis : ∀ i v, MeasurableSet[observed m T 0] {x | V (T^[i] x) = v} := by
    rw [show observed m T 0 = m from MeasurableSpace.comap_id]
    exact h.visible
  obtain ⟨G,gm,small,test⟩ := simultaneous hT
    (shifted_record hT.measurable (h.part.trans h.full) h.inc h.reveal mf fn)
    vis fi (p := p) (fun v a => blend_nn hl (qn a) (ln v a)) (fun v => blend_sum qs (ls v) hl)
    (shifted_comparison (p := fun x => p (V x)) hT (h.part.trans h.full)
      (h.symbol hT.measurable) bound)
    qn qs hc hd ht hu mb (fun x hx a => blend_floor hl sl (qn a) hd (floor x hx a))
  exact ⟨G,gm,small.trans (add_le_add
    (div_le_div_of_nonneg_right ea hc.le) le_rfl),test⟩

end CutOverlaps
