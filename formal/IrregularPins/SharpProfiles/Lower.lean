import IrregularPins.SharpProfiles.Earn

/-! The sharp universal lower bound, with both endpoint cases treated at once. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t a b : ℝ} {f : ℝ → ℝ}

theorem earn_alpha (P : Parameters d h q t) (F : Profile d t f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    earn f d h q a + (alpha h * f b - alpha h * f a) ≤ earn f d h q b := by
  refine long_walk ha hab hb (earn_mono P F) (F.cont.const_mul (alpha h)) ?_
  intro x y hx hxy hy hr
  apply le_trans _ (earn_step P F hx hxy hy hr)
  rw [← mul_sub]
  exact add_le_add le_rfl ((le_max_left _ _).trans (le_max_right _ _))

theorem earn_loss (P : Parameters d h q t) (F : Profile d t f) : t-1 ≤ T f d h q := by
  have hh : earn f d h q 0 + (f 1-1-(f 0-0)) ≤ earn f d h q 1 := by
    refine long_walk le_rfl zero_le_one le_rfl (earn_mono P F) (F.cont.sub continuousOn_id) ?_
    intro x y hx hxy hy hr
    apply le_trans _ (earn_step P F hx hxy hy hr)
    have he : f y-y-(f x-x) = f y-f x-(y-x) := by ring
    rw [id_eq,id_eq,he]
    exact add_le_add le_rfl ((le_max_right _ _).trans (le_max_right _ _))
  rw [earn_zero P F,F.zero] at hh
  unfold T
  linarith only [hh,F.floor 1 ⟨zero_le_one,le_rfl⟩]

theorem Parameters.alpha_eq (P : Parameters d h q t) : alpha h*h = h-1 :=
  div_mul_cancel₀ _ P.hpos.ne'

theorem lower_first (P : Parameters d h q t) (F : Profile d t f) :
    firstTerm h q t ≤ T f d h q := by
  have ha := F.debt_cont q
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : debt f q 0 ≤ debt f q x := by
    rw [debt,debt,F.zero]
    linarith only [F.floor x hx,mul_le_mul_of_nonneg_right P.floor hx.1]
  obtain ⟨v,H⟩ := first_hit ha
  have hv := band_sub H.band
  have hq := earn_debt P F H le_rfl hv.1
    (fun y hy => hl y ⟨hy.1,hy.2.trans hv.2⟩)
  have hz := earn_zero P F
  have hg : q*v ≤ earn f d h q 1 := by
    rw [hz] at hq
    simpa using hq.trans (earn_mono P F hv ⟨zero_le_one,le_rfl⟩ hv.2)
  obtain ⟨u,hu,he,hm⟩ := last_contact ha H (hl _ hv)
  have huv : u ≤ v := by linarith only [hu.2,hv.2]
  have hw := earn_debt P F H hu.1 huv hm
  have hx := earn_alpha P F le_rfl hu.1 (huv.trans hv.2)
  rw [hz,F.zero] at hx
  have hy := earn_alpha P F hv.1 hv.2 le_rfl
  have ht : alpha h*(f 1 - f v + f u)+q*(v-u) ≤ earn f d h q 1 := by
    linarith only [hw,hx,hy]
  have hh := mul_le_mul_of_nonneg_right ht P.hpos.le
  rw [add_mul,mul_right_comm, P.alpha_eq] at hh
  unfold debt at he
  have hh' : (h-1)*t+q*(1-v) ≤ earn f d h q 1*h := by
    linarith only [hh,congrArg (fun x => (h-1)*x) he,
      mul_le_mul_of_nonneg_left (F.floor 1 ⟨zero_le_one,le_rfl⟩)
        (show 0 ≤ h-1 by linarith [P.two]),
      mul_le_mul_of_nonneg_left hu.2 P.pos.le]
  rw [T,firstTerm,div_le_iff₀ (show 0 < h+1 by linarith [P.two])]
  linarith only [hh',hg]

theorem sharp_lower (P : Parameters d h q t) (F : Profile d t f) :
    sharp h q t ≤ T f d h q := by
  refine max_le (lower_first P F) (max_le ?_ (earn_loss P F))
  have he := earn_alpha P F le_rfl zero_le_one le_rfl
  rw [earn_zero P F,F.zero] at he
  unfold T
  linarith only [he,mul_le_mul_of_nonneg_left (F.floor 1 ⟨zero_le_one,le_rfl⟩) P.alpha_pos.le]

end SharpProfiles
