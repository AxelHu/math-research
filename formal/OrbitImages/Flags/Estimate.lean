import OrbitImages.Flags.Support

/-! The same slope works at every endpoint mass and for every
admissible function. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {v : L} {k d t : ℝ} {f : L → ℝ}

theorem sum_support (ht : ∀ x, s.Fixed x → r.dim (v ⊓ x) ≤ d + t * (r.dim x - k))
    (w : Blocks L) (hw : ∀ p ∈ w, s.Fixed p.1 ∧ 0 ≤ p.2) :
    value r w v ≤ mass w * d + t * (value r w ⊤ - mass w * k) := by
  induction w with
  | nil => simp [value,mass]
  | cons p w ih =>
    have hp := hw p List.mem_cons_self
    have he := mul_le_mul_of_nonneg_left (ht p.1 hp.1) hp.2
    have hw' := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    simp only [value, mass, List.map_cons, List.sum_cons, top_inf_eq] at hw' ⊢
    linarith

theorem Test.common_bound (h : Test s v k d) (h0 : r.val ⊥ = 0)
    (hd : 0 ≤ d) (hk : k ≤ r.dim ⊤) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ g : L → ℝ,
      Admissible s g → g v ≤ d + t * (g ⊤ - k) := by
  obtain ⟨t,ht,ht',he⟩ := h.support h0 hd hk
  refine ⟨t,ht,ht',?_⟩
  intro g hg
  obtain ⟨w,hw,hm,hg',hv⟩ := envelope h0 hg
  have hf := sum_support he w (fun p hp => (hw.support p hp).2.2)
  rw [hm,hg',one_mul,one_mul] at hf
  exact (hv v).trans hf

theorem Test.estimate (h : Test s v k d) (h0 : r.val ⊥ = 0)
    (hd : 0 ≤ d) (hk : k ≤ r.dim ⊤) (hf : Admissible s f) :
    f v ≤ d + max (f ⊤ - k) 0 := by
  obtain ⟨t,ht,ht',he⟩ := h.common_bound h0 hd hk
  apply (he _ hf).trans
  apply add_le_add le_rfl
  rcases le_total 0 (f ⊤ - k) with hpos|hneg
  · rw [max_eq_left hpos]
    exact mul_le_of_le_one_left hpos ht'
  · rw [max_eq_right hneg]
    exact mul_nonpos_of_nonneg_of_nonpos ht hneg

end OrbitFlags
