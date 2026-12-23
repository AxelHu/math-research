import CutOverlaps.HistorySetsCore

/-! There are no isolated coded points. Even for maps of different
lengths, equality on the attractor is equality on the open domain. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] {F : OpenFamily Ω f}

theorem diameter (F : OpenFamily Ω f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 0 < n → ∀ a ∈ level F n,
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist (act a x) (act a y) ≤ e n := by
  obtain ⟨q,hq,q1,C,_,bound⟩ := open_diameter F
  refine ⟨fun n => C*q^n,?_,?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le q1).const_mul C
  intro n hn a ha x hx y hy
  obtain ⟨w,rfl,rfl⟩ := (mem_level F).mp ha
  rw [read_word F w hx,read_word F w hy]
  exact bound w (List.ne_nil_of_length_pos hn) x hx y hy

namespace Core
variable (c : Core F K)
include c

theorem accumulation (hx : x ∈ K) : x ∈ closure (K \ {x}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨e,small,close⟩ := diameter F
  obtain ⟨n,hn,low⟩ := ((eventually_gt_atTop 0).and
    (small.eventually (gt_mem_nhds he))).exists
  obtain ⟨a,ha,y,hy,rfl⟩ := c.preimage n hx
  obtain ⟨i,ne⟩ := F.moves y (c.sub hy)
  have hz := c.forward i hy
  exact ⟨_,⟨c.maps ha hz,fun eq => ne (inj F ha (c.sub hz) (c.sub hy) eq)⟩,
    (close n hn a ha y (c.sub hy) _ (c.sub hz)).trans_lt low⟩

theorem infinite : K.Infinite := by
  obtain ⟨x,hx⟩ := c.live
  intro fin
  have closed : IsClosed (K \ {x}) := fin.diff.isClosed
  have bad := c.accumulation hx
  rw [closed.closure_eq] at bad
  exact bad.2 (mem_singleton x)

theorem detects (ha : a ∈ level F n) (hb : b ∈ level F m) :
    EqOn (act a) (act b) K ↔ a = b := by
  obtain ⟨x,hx⟩ := c.live
  refine ⟨fun eq => act_ext.mp ?_,fun eq => (act_ext.mpr eq).mono c.sub⟩
  refine (hol F ha).eqOn_of_preconnected_of_mem_closure (hol F hb)
    F.conn.isPreconnected (c.sub hx) (closure_mono ?_ (c.accumulation hx))
  exact fun _ h => ⟨eq h.1,h.2⟩

theorem contained (ho : o ∈ Ω) :
    attractor f o ⊆ K := by
  exact minimal F ho c.compact.isClosed c.sub c.live c.forward

theorem unique [Nonempty A] (ho : o ∈ Ω) : K = attractor f o := by
  refine Subset.antisymm ?_ (c.contained ho)
  intro x hx
  rw [←(Sets.compact F ho).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨e,small,close⟩ := diameter F
  obtain ⟨n,hn,low⟩ := ((eventually_gt_atTop 0).and
    (small.eventually (gt_mem_nhds he))).exists
  obtain ⟨a,ha,y,hy,rfl⟩ := c.preimage n hx
  obtain ⟨z,hz⟩ := nonempty f o
  exact ⟨_,(core F ho).maps ha hz,(close n hn a ha y (c.sub hy) z
    (inside F ho hz)).trans_lt low⟩

end Core

end CutOverlaps.History.Sets
