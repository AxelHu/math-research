import CutOverlaps.HorizonTests

/-!
# The exceptional probability for all future horizons

At each reveal use a predictable alarm. On the retained set we pay for
the union of all alarms, whose mass is controlled by one exterior error.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {V : Ω → β} {T : Ω → Ω}
    {M : ℕ → MeasurableSpace Ω}
    [Fintype α] [DecidableEq α] [Fintype β]

theorem Horizons.bound (h : Horizons m e m₀ T X V M) (hT : MeasurePreserving T μ μ)
    {L : β → α → ℝ} (valid : ∀ v, IsRow (L v))
    {q : α → ℝ} (hq : IsRow q) {l K c r δ u : ℝ}
    (hl : 0 < l) (sl : l ≤ 1) (hk : 0 ≤ K) (hu : 0 < u)
    (large : ∀ a, 1+l ≤ K*(l*q a)) (hc : 0 < c) (hd : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hb : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {B : Set Ω} (mb : MeasurableSet B) (floor : ∀ x ∉ B, ∀ a, 2*δ*q a ≤ L (V x) a) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ (l+K*(u+totalError μ e X (fun a x => L (V x) a)/u))/c + 4*μ.real B ∧
      OutsideTests μ T X M G q r c := by
  let v := fun a x => L (V x) a
  let Z := alarmResidual μ e X v
  let A := alarm μ M Z u
  let W := ⋃ j, A j
  let p := fun b a => blend l (q a) (L b a)
  let f := toll l K u W
  let F := fun j => toll l K u (A j)
  have mv (a : α) : Measurable[m] (v a) := h.toView.local_row fun b => L b a
  have iv (a : α) : Integrable (v a) μ := by
    refine Integrable.of_bound ((mv a).mono (h.part.trans h.full) le_rfl).aestronglyMeasurable
      1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg ((valid _).1 _)]
    exact (valid _).le a
  obtain ⟨iz,nz,ez⟩ := residual_data (e := e) (X := X) iv
  have pay : μ.real W ≤ totalError μ e X v / u := by
    rw [← ez]
    exact alarm_tail h.sub h.down iz nz hu
  have mw : MeasurableSet W := MeasurableSet.iUnion (fun j => h.sub j _ (alarm_seen j))
  have mf : Measurable f := toll_seen mw l K u
  have test : OutsideTests μ T X M (safe T f B c) q r c := by
    refine h.tests hT (F := F) (fun j => toll_seen (alarm_seen j) _ _ _)
      (fun _ => toll_nonneg hl hk hu _) (fun j => toll_le hk (Set.subset_iUnion A j) l u)
      (p := p) ?_ ?_ hq hc hd ht hb ?_
    · exact fun b => ⟨fun a => blend_nn hl (hq.1 a) ((valid b).1 a),
        blend_sum hq.2 (valid b).2 hl⟩
    · intro j
      exact posterior_blend (fun x => valid (V x)) iv (h.symbol hT.measurable)
        hq hl hk hu large h.full j (h.inside j) (fun a => (mv a).mono (h.contains j) le_rfl)
    · exact fun x hx a => blend_floor hl sl (hq.1 a) hd (floor x hx a)
  refine ⟨safe T f B c, (within_measurable hT.measurable mf c).inter
    (within_measurable hT.measurable (bit_measurable mb) (1/4)),?_,test⟩
  refine (safe_tail hT mf (toll_integrable mw _ _ _) (toll_nonneg hl hk hu _) mb hc).trans ?_
  rw [show (∫ x, f x ∂μ) = l+K*(u+μ.real W) from toll_mean mw l K u]
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl pay) hk)) hc.le) le_rfl

end CutOverlaps
