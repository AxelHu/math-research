import CutOverlaps.OnEvent

/-!
# One simultaneous conditional estimate

The test and the marking form a finite-valued challenge.
They may be read from the full exterior of the hidden string.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {V : Ω → β} {T : Ω → Ω}
    {M : ℕ → MeasurableSpace Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    [Fintype α] [DecidableEq α] [Fintype β]

theorem Horizons.tests (h : Horizons m e m₀ T X V M) (hT : MeasurePreserving T μ μ)
    (mf : ∀ j, Measurable[M j] (F j)) (nn : ∀ j x, 0 ≤ F j x) (ub : ∀ j, F j ≤ f)
    {p : β → α → ℝ} (rp : ∀ v, IsRow (p v))
    (hp : ∀ j a, ∀ᵐ x ∂μ, μ[letter X a | M j] x ≤
      Real.exp (F j x) * p (V x) a)
    {q : α → ℝ} (hq : IsRow q)
    {c r δ : ℝ} (hc : 0 < c) (hd : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {B : Set Ω} (floor : ∀ x ∉ B, ∀ a, δ*q a ≤ p (V x) a) :
    OutsideTests μ T X M (safe T f B c) q r c := by
  intro n D dv W mw
  let Y := Challenge α q r n × (Fin n → β)
  let C : Ω → Y := fun x => (D x,window T V n x)
  let P (v : Y) (i : ℕ) := if hi : i < n then p (v.2 ⟨i,hi⟩) else q
  have mv (v : Y) : MeasurableSet[revealAt m₀ M T n 0] {x | C x = v} := by
    apply h.initial n
    rw [show {x | C x = v} = {x | D x = v.1} ∩ {x | window T V n x = v.2} by
      ext x
      exact Prod.ext_iff]
    refine (dv v.1).inter (h.contains _ _ ?_)
    simp only [funext_iff,Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => h.visible i.val (v.2 i))
  have rows (v : Y) (i : ℕ) : IsRow (P v i) := by
    unfold P
    split
    · exact rp _
    · exact hq
  refine (h.record hT.measurable mf nn n).on_event (h.initial n _ mw) mv
    (fun v i => (rows v i).1) (fun v i => (rows v i).2) ?_
    (E := fun v => v.1.val.1) hq.1 hq.2 hc.le hd ht hu
    (marked := fun v => v.1.val.2) (fun v => v.1.property.1)
    (fun v => v.1.property.2) ?_ ?_
  · intro i il a
    rw [revealAt,if_pos il]
    have el := shifted_comparison (p := fun x => p (V x))
      hT (h.sub (n-i-1)) (h.symbol hT.measurable) (hp (n-i-1)) i a
    simpa only [P,dif_pos il,Function.comp_apply,C,window,payAt] using el
  · intro x gx
    obtain ⟨s,k,good⟩ := within_sites gx.2 n
    refine ⟨s,k,?_⟩
    intro i ii a
    simp only [P,dif_pos i.isLt,C,window]
    exact floor _ (good i ii) a
  · intro x gx
    refine le_trans ?_ (gx.1 n)
    exact sum_le_sum (fun i _ => ub _ _)

end CutOverlaps
