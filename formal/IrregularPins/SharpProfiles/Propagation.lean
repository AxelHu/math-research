import IrregularPins.SharpProfiles.First

/-! A backwards propagation lemma without a partition of the contact set. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {A : ℝ → ℝ} {u b v : ℝ}

/-- If a predicate propagates from a left minimum across short enough
intervals, it holds up to, but not necessarily at, the first hit.
No regularity or measurability of the predicate is needed. -/
theorem propagate (ha : ContinuousOn A (Icc 0 1)) (H : First A v) (hu : 0 ≤ u)
    (hmin : ∀ y ∈ Icc u v, A u ≤ A y)
    (R : ℝ → Prop) (hR : R u)
    (step : ∀ {x y}, u ≤ x → x ≤ y → y ≤ v → 2*y ≤ 1+x →
      (∀ z ∈ Icc x y, A x ≤ A z) → R x → R y)
    (hub : u ≤ b) (hb : b < v) : R b := by
  by_contra hf
  let B := {x | x ∈ Icc u b ∧ ¬R x}
  have hbB : b ∈ B := ⟨⟨hub,le_rfl⟩,hf⟩
  have high (x : ℝ) (hx : x ∈ B) : 1+u < 2*x := by
    by_contra! he
    have hxv := hx.1.2.trans hb.le
    exact hx.2 (step le_rfl hx.1.1 hxv he
      (fun y hy => hmin _ ⟨hy.1,hy.2.trans hxv⟩) hR)
  have hsub : B ⊆ Icc (1/2:ℝ) b :=
    fun x hx => ⟨by linarith only [high x hx,hu],hx.1.2⟩
  have hband : Icc (1/2:ℝ) b ⊆ band := Icc_subset_Icc le_rfl (hb.le.trans H.band.2)
  have hcl := closure_minimal hsub isClosed_Icc
  obtain ⟨r,hr,hrmin⟩ := (isCompact_Icc.closure_of_subset hsub).exists_isMinOn
    (closure_nonempty_iff.mpr ⟨b,hbB⟩)
    (ha.mono (Subset.trans hcl (Subset.trans hband band_sub)))
  -- Every failing x passes the constant lower test at level A(r).
  have subtest : B ⊆ tests A (fun _ => A r) := by
    intro x hx
    have hxb := hband (hsub hx)
    refine ⟨hxb,?_⟩
    obtain ⟨a,ha',hm⟩ := (isCompact_Icc (a:=2*x-1) (b:=x)).exists_isMinOn
      (nonempty_Icc.mpr (by linarith [hxb.2])) (ha.mono (window_sub hxb))
    have hua : u ≤ a := by linarith only [high x hx,ha'.1]
    have haB : a ∈ B := by
      refine ⟨⟨hua,ha'.2.trans hx.1.2⟩,?_⟩
      exact fun hg => hx.2 (step hua ha'.2 (hx.1.2.trans hb.le)
        (by linarith only [ha'.1]) (fun z hz => hm ⟨ha'.1.trans hz.1,hz.2⟩) hg)
    exact fun z hz => (hrmin (subset_closure haB)).trans (hm hz)
  -- The constant test persists in the closure. At r it is the hit test.
  have hrtest := closure_minimal subtest (tests_closed ha continuousOn_const) hr
  have hrhit : r ∈ tests A A := ⟨hrtest.1,hrtest.2⟩
  exact not_le.mpr ((hcl hr).2.trans_lt hb) (H.2 hrhit)

theorem close_right {u v : ℝ} (huv : u < v) {p : ℝ → Prop}
    (hc : IsClosed {x | p x}) (hp : ∀ x ∈ Ico u v, p x) : p v := by
  apply closure_minimal (show Ico u v ⊆ {x | p x} from fun x hx => hp x hx) hc
  rw [closure_Ico huv.ne]
  exact ⟨huv.le,le_rfl⟩

/-- In particular, for an increasing prefix value the q gain extends
through the first hit. This includes v = 1. -/
theorem gain (ha : ContinuousOn A (Icc 0 1)) (H : First A v) (hu : 0 ≤ u) (huv : u ≤ v)
    (hmin : ∀ y ∈ Icc u v, A u ≤ A y) (G : ℝ → ℝ) (q : ℝ)
    (hg : MonotoneOn G (Icc (0:ℝ) 1))
    (step : ∀ {x y}, 0 ≤ x → x < y → y ≤ 1 → 2*y ≤ 1+x →
      (∀ z ∈ Icc x y, A x ≤ A z) → G x + q*(y-x) ≤ G y) :
    G u + q*(v-u) ≤ G v := by
  rcases huv.eq_or_lt with he|hl
  · simp [he]
  apply close_right hl (p:=fun x => G u + q*(x-u) ≤ G v)
    (isClosed_le (continuous_const.add ((continuous_id.sub continuous_const).const_mul q))
      continuous_const)
  intro b hb
  have hv := H.band.2
  refine le_trans ?_ (hg ⟨hu.trans hb.1,hb.2.le.trans hv⟩ ⟨hu.trans huv,hv⟩ hb.2.le)
  refine propagate ha H hu hmin (fun x => G u + q*(x-u) ≤ G x) (by simp) ?_ hb.1 hb.2
  intro x y hx hxy hy hroom hleast he
  rcases hxy.eq_or_lt with rfl|h
  · exact he
  linarith only [step (hu.trans hx) h (hy.trans hv) hroom hleast,he]

end SharpProfiles
