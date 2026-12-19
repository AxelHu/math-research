import OrbitImages.Flags.Chord

/-! At a maximizing cut the two child intervals inherit disjoint
slope ranges, with the common secant as their shared endpoint. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] {r : Rank L} {a b c : L} {l u t : ℝ} {f : L → ℝ}

structure Band (r : Rank L) (f : L → ℝ) (a b : L) (l u : ℝ) : Prop where
  order : l ≤ u
  lower : ∀ x, a ≤ x → x ≤ b → l * (r.dim b - r.dim x) ≤ f b - f x
  upper : ∀ x, a ≤ x → x ≤ b → f x - f a ≤ u * (r.dim x - r.dim a)

theorem Band.secant (h : Band r f a b l u) (hab : a ≤ b) :
    ∃ t : ℝ, l ≤ t ∧ t ≤ u ∧ f b - f a = t * (r.dim b - r.dim a) := by
  rcases hab.eq_or_lt with he|hlt
  · subst b
    exact ⟨l,le_rfl,h.order,by simp⟩
  have hd := sub_pos.mpr (r.increase hlt)
  exact ⟨_, (le_div_iff₀ hd).2 (h.lower a le_rfl hab),
    (div_le_iff₀ hd).2 (h.upper b hab le_rfl), (div_mul_cancel₀ _ hd.ne').symm⟩

theorem Band.cut (h : Band r f a b l u) (hl : l ≤ t) (hu : t ≤ u)
    (hc : Greatest (fun x => f x - t * r.dim x) a b c) :
    Band r f a c t u ∧ Band r f c b l t := by
  refine ⟨⟨hu, ?_, fun x hx hxc => h.upper x hx (hxc.trans hc.right)⟩,
    ⟨hl, fun x hcx hxb => h.lower x (hc.left.trans hcx) hxb, ?_⟩⟩
  · intro x hx hxc
    linarith [hc.bound x hx (hxc.trans hc.right)]
  · intro x hcx hxb
    linarith [hc.bound x (hc.left.trans hcx) hxb]

theorem interior (he : f b - f a = t * (r.dim b - r.dim a))
    (hc : Greatest (fun x => f x - t * r.dim x) a b c)
    (hch : ¬ ∀ x, a ≤ x → x ≤ b → f x - f a ≤ t * (r.dim x - r.dim a)) :
    a < c ∧ c < b := by
  push Not at hch
  obtain ⟨x,hax,hxb,h⟩ := hch
  have hx := hc.bound x hax hxb
  constructor
  · refine lt_of_le_of_ne hc.left fun e => ?_
    rw [← e] at hx
    linarith
  · refine lt_of_le_of_ne hc.right fun e => ?_
    rw [e] at hx
    linarith

end OrbitFlags
