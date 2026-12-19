import OrbitImages.Flags.Support

/-! Every two-point interpolation is attained by an explicit
invariant supermodular function. This is an abstract rank claim,
independent of the realization by a separated similarity system. -/

open OrbitImages.ConnectedRank
noncomputable section

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {a b : L} {k : ℝ}

def Sym.PreservesMeets (s : Sym r ι) : Prop :=
  ∀ i x y, s.act i (x ⊓ y) = s.act i x ⊓ s.act i y

def pair (r : Rank L) (a b : L) (k : ℝ) (v : L) : ℝ :=
  interp k (r.dim a) (r.dim b) (r.dim (v ⊓ a)) (r.dim (v ⊓ b))

theorem pair_super (ha : r.dim a ≤ k) (hb : k ≤ r.dim b) : Super (pair r a b k) := by
  obtain ⟨hq,hq',_⟩ := weights ha hb
  intro x y
  have ax := mul_le_mul_of_nonneg_left (r.meet_super a x y) (sub_nonneg.mpr hq')
  have bx := mul_le_mul_of_nonneg_left (r.meet_super b x y) hq
  simp only [pair,interp,inf_comm a,inf_comm b] at ax bx ⊢
  linarith

theorem pair_invariant (hm : s.PreservesMeets) (ha : s.Fixed a) (hb : s.Fixed b)
    (i : ι) (x : L) : pair r a b k (s.act i x) = pair r a b k x := by
  have ax := hm i x a
  have bx := hm i x b
  rw [ha i] at ax
  rw [hb i] at bx
  simp only [pair,← ax,← bx,Rank.dim,s.preserve]

variable [BoundedOrder L]

theorem pair_total (ha : r.dim a ≤ k) (hb : k ≤ r.dim b) : pair r a b k ⊤ = k := by
  simpa only [pair,interp,top_inf_eq] using (weights ha hb).2.2

theorem pair_admissible (hm : s.PreservesMeets) (h0 : r.val ⊥ = 0)
    (hfa : s.Fixed a) (hfb : s.Fixed b) (ha : r.dim a ≤ k) (hb : k ≤ r.dim b) :
    Admissible s (pair r a b k) := by
  have hz : pair r a b k ⊥ = 0 := by simp [pair,interp,Rank.dim,h0]
  have bound (x : L) : pair r a b k x ≤ min k (r.dim x) :=
    interp_bound ha hb (r.mono inf_le_right) (r.mono inf_le_right)
      (r.mono inf_le_left) (r.mono inf_le_left)
  refine ⟨hz,pair_super ha hb,pair_invariant hm hfa hfb,zero_le_one,?_,?_⟩
  · intro x _ _
    rw [zero_mul,pair_total ha hb]
    exact sub_nonneg.mpr ((bound x).trans (min_le_left _ _))
  · intro x _ _
    rw [hz,sub_zero,one_mul,show r.dim ⊥ = 0 by simp [Rank.dim,h0],sub_zero]
    exact (bound x).trans (min_le_right _ _)

end OrbitFlags
