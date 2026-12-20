import HolomorphicSpectra.Values

/-!
# One-sided slope of a finite or compact lower envelope

The active set at the left endpoint need not be finite.
-/

noncomputable section
namespace HolomorphicSpectra
open Set Filter Topology

structure Envelope (A : Set Point) (u : ℝ) (f g : Point → ℝ) (H : ℝ → ℝ) : Prop where
  length : 0 < u
  base : Continuous f
  slope : Continuous g
  zero : H 0 = 0
  below : ∀ t ∈ Icc 0 u, ∀ x ∈ A, H t ≤ f x + t * g x
  attained : ∀ t ∈ Icc 0 u, ∃ x ∈ A, H t = f x + t * g x

structure Active (A : Set Point) (f g : Point → ℝ) (a : ℝ) : Prop where
  point : ∃ x ∈ A, f x = 0 ∧ g x = a
  least : ∀ x ∈ A, f x = 0 → a ≤ g x

namespace Envelope

variable {A : Set Point} {f g : Point → ℝ} {H : ℝ → ℝ} {a t v u : ℝ}

theorem nonneg (e : Envelope A u f g H) : ∀ x ∈ A, 0 ≤ f x := by
  intro x hx
  simpa only [e.zero, zero_mul, add_zero] using e.below 0 ⟨le_rfl, e.length.le⟩ x hx

theorem active (e : Envelope A u f g H) (h : IsCompact A) :
    ∃ a, Active A f g a := by
  let S := A ∩ {x | f x = 0}
  have hs : IsCompact S := h.inter_right (isClosed_eq e.base continuous_const)
  obtain ⟨y, hy, ey⟩ := e.attained 0 ⟨le_rfl, e.length.le⟩
  have hz : f y = 0 := by simpa only [e.zero, zero_mul, add_zero] using ey.symm
  obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn ⟨y, hy, hz⟩ e.slope.continuousOn
  exact ⟨g x, ⟨x, hx.1, hx.2, rfl⟩, fun _ hw he => hm ⟨hw, he⟩⟩

theorem ray (e : Envelope A u f g H) (ht : t ∈ Icc 0 u) (ha : Active A f g a) :
    H t ≤ t * a := by
  obtain ⟨x, hx, hf, hg⟩ := ha.point
  simpa only [hf, hg, zero_add] using e.below t ht x hx

theorem chord (e : Envelope A u f g H) (ht : 0 ≤ t) (tv : t ≤ v) (hv : v ∈ Ioc 0 u) :
    H v * (t / v) ≤ H t := by
  obtain ⟨x, hx, ex⟩ := e.attained t ⟨ht, tv.trans hv.2⟩
  have b := e.below v ⟨hv.1.le, hv.2⟩ x hx
  rw [← mul_div_assoc, ex]
  apply (div_le_iff₀ hv.1).mpr
  nlinarith only [mul_le_mul_of_nonneg_right b ht, mul_le_mul_of_nonneg_left tv (e.nonneg x hx)]

theorem uniform (e : Envelope A u f g H) (h : IsCompact A) (ha : Active A f g a)
    {b : ℝ} (hb : b < a) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x ∈ A, t * b < f x + t * g x := by
  have easy : ∀ t > 0, ∀ x ∈ A, b < g x → t * b < f x + t * g x := by
    intro t ht x hx hh
    linarith only [e.nonneg x hx, mul_lt_mul_of_pos_left hh ht]
  let S := A ∩ {x | g x ≤ b}
  have hs : IsCompact S := h.inter_right (isClosed_le e.slope continuous_const)
  by_cases empty : S.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn empty e.base.continuousOn
    have pos : 0 < f y := by
      apply lt_of_le_of_ne (e.nonneg y hy.1)
      exact fun he => not_le_of_gt hb ((ha.least y hy.1 he.symm).trans hy.2)
    obtain ⟨z, _, hcost⟩ := hs.exists_isMinOn empty e.slope.continuousOn
    let M := |b - g z| + 1
    have hM : 0 < M := by dsimp [M]; linarith only [abs_nonneg (b - g z)]
    refine ⟨f y / M, div_pos pos hM, fun t ht x hx => ?_⟩
    rcases lt_or_ge b (g x) with he | he
    · exact easy t ht.1 x hx he
    have hx' : x ∈ S := ⟨hx, he⟩
    have l : b - g x ≤ M := by
      dsimp [M]
      linarith only [le_abs_self (b - g z), show g z ≤ g x from hcost hx']
    have hf : f y ≤ f x := hmin hx'
    nlinarith only [(lt_div_iff₀ hM).mp ht.2, mul_le_mul_of_nonneg_left l ht.1.le, hf]
  refine ⟨1, zero_lt_one, fun t ht x hx => easy t ht.1 x hx ?_⟩
  exact lt_of_not_ge (fun le => empty ⟨x, hx, le⟩)

theorem limit (e : Envelope A u f g H) (h : IsCompact A) (ha : Active A f g a) :
    Tendsto (fun t => H t / t) (𝓝[>] 0) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, close⟩ := e.uniform h ha (sub_lt_self a hε)
  apply eventually_of_mem (Ioo_mem_nhdsGT (lt_min hδ e.length))
  intro t ht
  have hd := lt_min_iff.mp ht.2
  have ht' : t ∈ Icc 0 u := ⟨ht.1.le, hd.2.le⟩
  obtain ⟨x, hx, ex⟩ := e.attained t ht'
  have hi : H t / t ≤ a := by
    rw [div_le_iff₀ ht.1, mul_comm a]
    exact e.ray ht' ha
  have lo : a - ε < H t / t := by
    rw [lt_div_iff₀ ht.1, mul_comm, ex]
    exact close t ⟨ht.1, hd.1⟩ x hx
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith only [hi, hε], by linarith only [lo]⟩

end Envelope
end HolomorphicSpectra
