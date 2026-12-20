import HolomorphicOverlaps.PlaneQuiet

/-!
# A fixed number of shrunken separated points, independent of the graph size
-/

noncomputable section
namespace HolomorphicOverlaps.Arena.Tracks
open Set

variable {S I κ : Type*} {b : κ → κ} {F : κ → PartialEquiv I I}
  {A : Layout κ} {p : ℂ} {e η τ c r s : ℝ} {n : ℕ}
  {g : Arena S I κ b F} {G f : S → ℂ → ℂ} {i j k : S}

lemma grow (h : g.Tracks A G f e η τ c) (ha : A.Room p r e)
    (hs : 0 < s) (hl : s ≤ e) (hi : g.join i j) (hk : g.join k j)
    (hn : g.label i ≠ g.label k) (hx : Cloud (g.Quiet A f τ i) n s) :
    Cloud (g.Quiet A f τ j) (n + 1) (c * s) := by
  obtain ⟨x, hx'⟩ := h.quiet ha k
  let P := fun z => g.Quiet A f τ i z ∨ g.Quiet A f τ k z
  have hu : Cloud P (n + 1) s :=
    hx.adjoin hs (x := x) (.inr hx') (fun _ hz => .inl hz)
      (fun y hy => hl.trans (ha.gap hn.symm hx'.1 hy.1))
  have he (z : ℂ) (hz : P z) : ∃ t, g.join t j ∧ g.Quiet A f τ t z := by
    rcases hz with hz | hz
    · exact ⟨i, hi, hz⟩
    · exact ⟨k, hk, hz⟩
  refine hu.map (G j) h.positive ?_ ?_
  · intro z hz
    obtain ⟨t, ht, hz'⟩ := he z hz
    exact h.keep ht z hz'
  · intro z hz w hw
    obtain ⟨t, ht, hz'⟩ := he z hz
    obtain ⟨l, hl, hw'⟩ := he w hw
    exact h.lower ht hl z hz'.1 w hw'.1

theorem spread (h : g.Tracks A G f e η τ c) (ha : A.Room p r e) (n : ℕ) (i : S) :
    Cloud (g.Quiet A f τ i) (n + 1) (c^(2*n) * e) := by
  have hc := h.positive
  have hc' : c ≤ 1 := by linarith [h.small]
  have he := h.radius
  induction n generalizing i with
  | zero =>
    obtain ⟨x, hx⟩ := h.quiet ha i
    exact Cloud.single hx _
  | succ n ih =>
    let s := c^(2*n) * e
    have hs : 0 < s := by unfold s; positivity
    have hl : s ≤ e := mul_le_of_le_one_left he.le (pow_le_one₀ hc.le hc')
    have step (j : S) (hj : g.wide j) : Cloud (g.Quiet A f τ j) (n + 1 + 1) (c * s) := by
      obtain ⟨u, v, hu, hv, hn⟩ := g.two j hj
      exact h.grow ha hs hl hu hv hn (ih u)
    rw [show c ^ (2 * (n+1)) * e = c * (c * s) by unfold s; rw [Nat.mul_succ, pow_add]; ring]
    rcases g.early i with hi | ⟨j, hj, hw⟩
    · exact (step i hi).smaller (mul_le_of_le_one_left (by positivity) hc')
    · exact h.transport hj (step j hw)

end HolomorphicOverlaps.Arena.Tracks
