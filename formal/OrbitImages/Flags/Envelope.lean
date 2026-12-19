import OrbitImages.Flags.Band

/-! One common finite flag dominates the whole function, and its
expected rank is exactly the endpoint value. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {f : L → ℝ}

theorem build (hf : Super f) (hi : ∀ i x, f (s.act i x) = f x)
    (n : ℕ) {a b : L} (ha : s.Fixed a) (hb : s.Fixed b) (hab : a ≤ b)
    (hn : r.val b < r.val a + n) {l u : ℝ} (h : Band r f a b l u) :
    ∃ w, Majorant s f a b l u w := by
  induction n generalizing a b l u with
  | zero =>
    have := r.strict.monotone hab
    omega
  | succ n ih =>
    obtain ⟨t, hl, hu, he⟩ := h.secant hab
    by_cases hch : ∀ x, a ≤ x → x ≤ b → f x - f a ≤ t * (r.dim x - r.dim a)
    · exact ⟨_, chord hf ha hb hab hl hu he hch⟩
    obtain ⟨c, hc⟩ := greatest r.val r.strict _ (r.tilt hf t) hab
    have hfix := s.fixed_max ha hb hi hc
    obtain ⟨hac, hcb⟩ := interior he hc hch
    obtain ⟨hL,hR⟩ := h.cut hl hu hc
    obtain ⟨w,hw⟩ := ih ha hfix hac.le (by have := r.strict hcb; omega) hL
    obtain ⟨z,hz⟩ := ih hfix hb hcb.le (by have := r.strict hac; omega) hR
    exact ⟨_, hw.join hz hac.le hcb.le⟩

variable [BoundedOrder L]

structure Admissible (s : Sym r ι) (f : L → ℝ) : Prop where
  zero : f ⊥ = 0
  super : Super f
  invariant : ∀ i x, f (s.act i x) = f x
  endpoints : Band r f ⊥ ⊤ 0 1

theorem envelope (h0 : r.val ⊥ = 0) (h : Admissible s f) :
    ∃ w, Flag s ⊥ ⊤ w ∧ mass w = 1 ∧ value r w ⊤ = f ⊤ ∧ ∀ v, f v ≤ value r w v := by
  obtain ⟨w, hw⟩ := build h.super h.invariant (r.val ⊤ + 1)
    s.bot s.top bot_le (by omega) h.endpoints
  have he (v : L) : cost r f ⊥ ⊤ 0 1 v = f v := by
    simp [cost, Rank.dim, h0, h.zero]
  exact ⟨w,hw.toFlag,by simpa using hw.total,
    (hw.tight ⊤ le_rfl).symm.trans (he _),fun v => (he v).symm.trans_le (hw.dominates v)⟩

end OrbitFlags
