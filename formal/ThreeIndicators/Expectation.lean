import ThreeIndicators.Assignments

/-! The upper bound through a distribution on the six priority orders. -/

noncomputable section
namespace ThreeIndicators

variable {x y z s D : ℝ} {p q r : Loads} {m : Masses}

theorem weighted_budget (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : s = x+y+z)
    (h : Covers D p q r) :
    budget s x y z p + budget s y z x q + budget s z x y r ≤ D := by
  have hs : 0 < s := by rw [he]; positivity
  have hp : 0 ≤ nextProb s x y z := by unfold nextProb; positivity
  have hp' : 0 ≤ nextProb s x z y := by unfold nextProb; positivity
  have hq : 0 ≤ nextProb s y z x := by unfold nextProb; positivity
  have hq' : 0 ≤ nextProb s y x z := by unfold nextProb; positivity
  have hr : 0 ≤ nextProb s z x y := by unfold nextProb; positivity
  have hr' : 0 ≤ nextProb s z y x := by unfold nextProb; positivity
  have hs₁ : startProb s x + startProb s y + startProb s z = 1 := by
    rw [startProb,startProb,startProb,← add_div,← add_div,← he,div_self hs.ne']
  rw [start_split hs hy hz x,start_split hs hz hx y,start_split hs hx hy z] at hs₁
  unfold budget
  rw [start_split hs hy hz x,start_split hs hz hx y,start_split hs hx hy z,
    end_split hx hy hz he,end_split hy hz hx (by linarith only [he]),
    end_split hz hx hy (by linarith only [he])]
  linarith only [mul_le_mul_of_nonneg_left h.ijk hp,mul_le_mul_of_nonneg_left h.ikj hp',
    mul_le_mul_of_nonneg_left h.jki hq,mul_le_mul_of_nonneg_left h.jik hq',
    mul_le_mul_of_nonneg_left h.kij hr,mul_le_mul_of_nonneg_left h.kji hr',
    congrArg (fun u : ℝ => u*D) hs₁]

theorem budget_all (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : assignmentBound D x y z m) (t : ℝ) :
    2*t*score x y z m ≤ clock x y z + t^2 * D := by
  have hs := add_pos (add_pos hx hy) hz
  let l := tripleRoot x y z
  let a := pairRoot y z
  let b := pairRoot z x
  let c := pairRoot x y
  let p := loads x y z m
  let q := loads y z x m.rotate
  let r := loads z x y m.rotate.rotate
  have e := weighted_budget hx hy hz rfl h
  have f := (add_le_add (add_le_add (block_budget hx hy hz hs t l a b c p)
    (block_budget hy hz hx hs t l b c a q)) (block_budget hz hx hy hs t l c a b r))
  dsimp only [l,a,b,c,p,q,r] at f
  rw [← split_score hx hy hz m]
  simp only [clock]
  linarith only [f,mul_le_mul_of_nonneg_left e (sq_nonneg t)]

theorem from_budget {G D M : ℝ} (hd : 0 < D)
    (h : ∀ t, 2*t*M ≤ G+t^2*D) : M^2 ≤ G*D := by
  have hk := h (M/D)
  field_simp at hk
  linarith only [hk]

theorem score_le_clock (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < D)
    (h : assignmentBound D x y z m) :
    (score x y z m)^2 ≤ clock x y z * D :=
  from_budget hd (budget_all hx hy hz h)

end ThreeIndicators
