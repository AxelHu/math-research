import CutOverlaps.HistoryVarGuard

/-! A single orientation works for every member of a mixed row.
The nonzero drift of the guard is continuous on a right neighborhood
of zero even when the ordinary mean drift vanishes. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

theorem sign_near {f : ℝ → ℝ} (continuous : Continuous f)
    (nz : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), f t < 0) ∨ ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  obtain ⟨u,hu,safe⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp nz
  have good : Ioo 0 u ∈ 𝓝[>] (0:ℝ) := mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨u,hu,Subset.rfl⟩
  by_cases all : ∀ t ∈ Ioo 0 u, f t < 0
  · exact Or.inl (mem_of_superset good all)
  right
  push Not at all
  obtain ⟨t,ht,pos⟩ := all
  filter_upwards [good] with s hs
  by_contra! bad
  obtain ⟨w,hw,h⟩ := isPreconnected_Ioo.intermediate_value hs ht
    continuous.continuousOn (show 0 ∈ Icc (f s) (f t) from ⟨bad,pos⟩)
  exact safe hw h

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

theorem oriented (active : ∃ a, v (q.a a) ≠ 1) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), r.drift q v ≤ 0 ∧ r.bias q v t < 0) ∨
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ r.drift q v ∧ 0 < r.bias q v t := by
  have orient := r.orientation q v active
  have nz := orient.mono (fun _ h => h.elim (fun e => e.2.ne) (fun e => e.2.ne'))
  have cont : Continuous (r.bias q v) := by unfold bias weight;fun_prop
  rcases sign_near cont nz with h|h
  · left
    filter_upwards [h,orient] with t ht test
    exact test.resolve_right fun bad => ht.not_ge bad.2.le
  right
  filter_upwards [h,orient] with t ht test
  exact test.resolve_left fun bad => ht.not_ge bad.2.le

omit [Fintype A] in
theorem cheaper {ε B : ℝ} (e : 0 < ε) (p : 0 < B) :
    ∀ᶠ i in atTop, Real.exp (-(ε * (r.n i:ℝ))) ≤ B := by
  filter_upwards [(r.top.const_mul_atTop e).eventually
    (eventually_ge_atTop (-Real.log B))] with i h
  exact (Real.exp_le_exp.mpr (neg_le.mp h)).trans_eq (Real.exp_log p)

end Schedule

end CutOverlaps.History.Sets.Variation
