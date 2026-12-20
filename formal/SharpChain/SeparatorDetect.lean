import SharpChain.SeparatorRuns
import SharpChain.SeparatorEdge

/-! Sharp location of a first cut on the path, using only the two
initial runs and the diagonal errors at four ranks. -/

namespace SharpChain.Separation

private theorem single_good {h x m : ℝ}
    (hp : singlePenalty h x ≤ 1/1600) (hm : m^2 ≤ (h*x)^2 + 1/1600) :
    19/20 ≤ x ∧ 89/100 < x-m := by
  unfold singlePenalty at hp
  have h1 : 19/20 ≤ x := by
    by_contra! hlt
    nlinarith only [hlt,hp,sq_nonneg (h*x)]
  have h2 : m < 3/50 := by
    by_contra! h
    nlinarith only [h,hm,hp,sq_nonneg (x-1)]
  exact ⟨h1, by linarith only [h1,h2]⟩

private theorem double_good {h x m : ℝ}
    (hp : doublePenalty x ≤ 1/1600) (hh : h^2 ≤ 7/50)
    (hm : m^2 ≤ (h*x)^2 + 1/1600) : 1/5 < x-m := by
  unfold doublePenalty at hp
  have hx : 3/8 ≤ x := by
    by_contra! h
    nlinarith only [hp,h]
  have hm' : m ≤ 3/8*x + 1/40 := by
    by_contra! h
    have hn : 0 ≤ 3/8*x + 1/40 := by linarith only [hx]
    have hi := pow_le_pow_left₀ hn h.le 2
    linarith only [hi,hm,mul_le_mul_of_nonneg_right hh (sq_nonneg x),sq_nonneg x,hx]
  linarith only [hx,hm']

private theorem single_left {x m z n : ℝ}
    (h : 19/20 ≤ x ∧ 89/100 < x-m) (hz : 1/5 < z-n) :
    Test x m z n :=
  ⟨by linarith only [h.2,hz], Or.inl (by linarith only [h.1,hz])⟩

private theorem single_right {x m z n : ℝ}
    (h : 19/20 ≤ z ∧ 89/100 < z-n) (hx : 1/5 < x-m) :
    Test x m z n :=
  ⟨by linarith only [h.2,hx], Or.inr (by linarith only [h.1,hx])⟩

/-- On an odd near-minimal path the two-rank cut test always succeeds
at ranks 1 and 3, or at ranks 2 and 4. -/
theorem Near.detect {d : ℕ} {h x m : ℕ → ℝ} (H : Near d h x) (hd : 5 ≤ d)
    (hm : ∀ i, 1 ≤ i → i < d → m i ^ 2 ≤ (h i * x i)^2 + 1/1600) :
    Test (x 1) (m 1) (x 3) (m 3) ∨ Test (x 2) (m 2) (x 4) (m 4) := by
  rcases H.run (show 0 < d by omega) H.first_small H.start with
    ⟨_,h2,he2,hp1⟩ | ⟨_,h3,he3,_,_,hp2⟩
  · have ha := single_good hp1 (hm 1 (by omega) (by omega))
    left
    refine single_left ha ?_
    rcases H.run (show 2 < d by omega) h2 he2 with
      ⟨_,_,_,hp3⟩ | ⟨_,_,_,_,hp3,_⟩
    · have hb := single_good hp3 (hm 3 (by omega) (by omega))
      linarith only [hb.2]
    · exact double_good hp3 (H.cap 3) (hm 3 (by omega) (by omega))
  · have ha := double_good hp2 (H.cap 2) (hm 2 (by omega) (by omega))
    right
    rcases H.run (show 3 < d by omega) h3 he3 with
      ⟨_,_,_,hp4⟩ | ⟨_,_,_,ho,_,_⟩
    · exact single_right (single_good hp4 (hm 4 (by omega) (by omega))) ha
    · have := H.odd
      omega

end SharpChain.Separation
