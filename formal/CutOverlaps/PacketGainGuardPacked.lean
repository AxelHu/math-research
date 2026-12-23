import CutOverlaps.PacketGainGuardMatch

/-! Mass missing in a partial matching is paid by the variation of
the two marginal distributions. Each direction has its own loss. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {A B : X → Prop} {p : X → I} {f : PartialEquiv X X} {c : ℝ}

def layer (A : X → Prop) (c : ℝ) (x : X) := if A x then c else 0

omit [Fintype X] in
theorem layer_nonneg (A : X → Prop) (hc : 0 ≤ c) (x : X) : 0 ≤ layer A c x := by
  unfold layer
  split <;> simp [hc]

omit [Fintype I] in
theorem Full.move (h : Full p A B f) :
    aggregate p (fun x => share f (layer A c) (layer B c) x) =
    aggregate p (fun y => share f.symm (layer B c) (layer A c) y) := by
  funext i
  rw [aggregate_apply,aggregate_apply]
  unfold share
  simp only [ite_mul,zero_mul]
  rw [← sum_filter, ← sum_filter, PartialEquiv.symm_source,
    ← sum_source f (fun y => min (layer B c y) (layer A c (f.symm y)) *
      (if p y = i then 1 else 0))]
  refine sum_congr rfl fun x hx => ?_
  have hx' := (mem_filter.mp hx).2
  rw [f.left_inv hx', (h.valid x hx').2.2, min_comm]

omit [Fintype I] in
theorem Full.kept (h : Full p A B f) (i : I)
    (all : ∀ x, A x → p x = i → x ∈ f.source) :
    aggregate p (fun x => share f (layer A c) (layer B c) x) i =
      aggregate p (layer A c) i := by
  unfold aggregate
  refine sum_congr rfl fun x hx => ?_
  by_cases hs : x ∈ f.source
  · obtain ⟨ha,hb,_⟩ := h.valid x hs
    simp [share,layer,hs,ha,hb]
  have hn : ¬ A x := fun hx' => hs (all x hx' (mem_filter.mp hx).2)
  simp [share,layer,hs,hn]

theorem Full.lost (h : Full p A B f) (c : ℝ) :
    loss f (layer A c) (layer B c) ≤
      ∑ i, |aggregate p (layer A c) i - aggregate p (layer B c) i| := by
  unfold loss
  rw [←aggregate_total p (layer A c),
    ←aggregate_total p (fun x => share f (layer A c) (layer B c) x), ←sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases ok : ∀ x, A x → p x = i → x ∈ f.source
  · rw [h.kept i ok, sub_self]
    exact abs_nonneg _
  push Not at ok
  obtain ⟨x,hx,eq,no⟩ := ok
  rw [h.move, h.flip.kept i (fun y hy e => h.saturated x hx no y hy (e.trans eq.symm))]
  exact le_abs_self _

end DistinctPressure.PacketGain.Guarding
