import IrregularPins.SharpProfiles.Definitions

/-! Telescoping over disjoint paid intervals in any order, including touching endpoints. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {z : Ticket} {x : ℝ}

theorem Valid.start (H : Valid x z) : 0 ≤ z.a := H.left.trans H.anchor

theorem Valid.stop (H : Valid x z) : z.a ≤ x := H.length.le.trans H.right

theorem Valid.extend {y : ℝ} (H : Valid x z) (hxy : x ≤ y) : Valid y z :=
  ⟨H.left,H.anchor,H.length,H.right.trans hxy,H.room⟩

theorem Plan.extend {l : List Ticket} {y : ℝ} (H : Plan x l) (hxy : x ≤ y) : Plan y l :=
  ⟨fun _ hz => (H.valid _ hz).extend hxy,H.separate⟩

theorem Plan.add {l : List Ticket} {a b : ℝ} (H : Plan a l) (ha : 0 ≤ a)
    (hab : a < b) (hb : 2*b ≤ 1+a) : Plan b (⟨a,a,b⟩ :: l) := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨fun w hw => Or.inr (H.valid w hw).right,H.separate⟩⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hw
  · exact ⟨ha,le_rfl,hab,le_rfl,hb⟩
  · exact (H.valid _ hw).extend hab.le

/-- Erase the increase of the potential on the first interval. Every other
charged interval lies on one side and retains its original increase. -/
theorem disjoint_sum {l : List Ticket} (H : Plan x l) (hx : 0 ≤ x) (w : Ticket → ℝ)
    (G : ℝ → ℝ) (hg : Monotone G) (hw : ∀ z ∈ l, w z ≤ G z.b - G z.a) :
    (l.map w).sum ≤ G x - G 0 := by
  induction l generalizing G with
  | nil =>
    simpa using hg hx
  | cons z l ih =>
    obtain ⟨hc,hs⟩ := List.pairwise_cons.mp H.separate
    have hl : Plan x l := ⟨fun _ h => H.valid _ (List.mem_cons_of_mem _ h),hs⟩
    have hz := H.valid z List.mem_cons_self
    let F (r : ℝ) := min (G r) (G z.a) + max (G r-G z.b) 0
    have hm : Monotone F := by
      intro r s h
      exact add_le_add (min_le_min (hg h) le_rfl)
        (max_le_max (sub_le_sub (hg h) le_rfl) le_rfl)
    have h₁ {r : ℝ} (h : r ≤ z.a) : F r = G r := by
      unfold F
      rw [min_eq_left (hg h),max_eq_right (sub_nonpos.mpr (hg (h.trans hz.length.le))),add_zero]
    have h₂ {r : ℝ} (h : z.b ≤ r) : F r = G z.a + (G r-G z.b) := by
      unfold F
      rw [min_eq_right (hg (hz.length.le.trans h)),max_eq_left (sub_nonneg.mpr (hg h))]
    have hr (y : Ticket) (hy : y ∈ l) : w y ≤ F y.b - F y.a := by
      have hp := hw y (List.mem_cons_of_mem _ hy)
      have hh := (hl.valid _ hy).length.le
      rcases hc y hy with he|he
      · rw [h₂ (he.trans hh),h₂ he]
        linarith only [hp]
      · rw [h₁ he,h₁ (hh.trans he)]
        exact hp
    have hh := ih hl F hm hr
    rw [h₁ hz.start,h₂ hz.right] at hh
    rw [List.map_cons,List.sum_cons]
    linarith only [hw z List.mem_cons_self,hh]

end SharpProfiles
