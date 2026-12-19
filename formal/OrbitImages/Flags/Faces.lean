import OrbitImages.Flags.Support

/-! The extremal optimizers over all slopes form a single chain.
This chain depends on the tested subspace, not the requested rank. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {v x y : L} {t u : ℝ}

structure Best (s : Sym r ι) (v : L) (t : ℝ) (x : L) : Prop where
  fixed : s.Fixed x
  bound : ∀ y, s.Fixed y →
    r.dim (v ⊓ y) - t*r.dim y ≤ r.dim (v ⊓ x) - t*r.dim x

theorem Best.meet (hx : Best s v t x) (hy : Best s v t y) : Best s v t (x ⊓ y) := by
  refine ⟨s.meet hx.fixed hy.fixed,?_⟩
  intro z hz
  have hj := hy.bound (x ⊔ y) (s.join hx.fixed hy.fixed)
  have hm := r.tilt (r.meet_super v) t x y
  linarith [hx.bound z hz]

theorem Best.join (hx : Best s v t x) (hy : Best s v t y) : Best s v t (x ⊔ y) := by
  refine ⟨s.join hx.fixed hy.fixed,?_⟩
  intro z hz
  have hj := hy.bound (x ⊓ y) (s.meet hx.fixed hy.fixed)
  have hm := r.tilt (r.meet_super v) t x y
  linarith [hx.bound z hz]

theorem Best.ordered (hx : Best s v t x) (hy : Best s v u y) (htu : u < t) : x ≤ y := by
  have hm := hx.bound (x ⊓ y) (s.meet hx.fixed hy.fixed)
  have hj := hy.bound (x ⊔ y) (s.join hx.fixed hy.fixed)
  have hr := congrArg (fun b => u*b) (r.sum x y)
  have hs : (t-u) * (r.dim x - r.dim (x ⊓ y)) ≤ 0 := by
    linarith [r.meet_super v x y]
  have e : x ⊓ y = x := by
    apply le_antisymm inf_le_left
    by_contra hn
    have he := r.increase (lt_of_le_not_ge inf_le_left hn)
    exact hs.not_gt (mul_pos (sub_pos.mpr htu) (sub_pos.mpr he))
  exact inf_eq_left.mp e

def Vertex (s : Sym r ι) (v x : L) : Prop :=
  ∃ t, Best s v t x ∧ ((∀ z, Best s v t z → x ≤ z) ∨ (∀ z, Best s v t z → z ≤ x))

theorem comparable (hx : Vertex s v x) (hy : Vertex s v y) : x ≤ y ∨ y ≤ x := by
  obtain ⟨t,hx,ex⟩ := hx
  obtain ⟨u,hy,_⟩ := hy
  rcases lt_trichotomy t u with h|h|h
  · exact Or.inr (hy.ordered hx h)
  · subst u
    exact ex.imp (fun he => he y hy) (fun he => he y hy)
  · exact Or.inl (hx.ordered hy h)

end OrbitFlags
