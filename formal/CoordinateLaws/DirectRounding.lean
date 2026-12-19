import CoordinateLaws.FiniteRounding

/-! Direct localization from coordinatewise linearization errors.
The competing offset starts unrestricted. No inverse matrix, fitted
weight vector, or lower-penalty bound on a prescribed box is assumed. -/

noncomputable section

namespace CoordinateLaws.Optimal.Rounding
open Finset

def radius (x y z : ℝ) : ℝ := |x| + |y| + |z|

def tolerance (x y z : ℝ) : ℝ := 1/100000 + radius x y z / 10000000

def RowBounds (x y z i j k δ : ℝ) : Prop :=
  first x y ≤ 1 + δ + 2*i/3 ∧
  second x y z ≤ 1 + δ + 2*j/3 ∧
  third x y z ≤ 1 + δ + 2*k/3

variable {x y z i j k δ : ℝ}

theorem row_tolerance {u v w b : ℝ}
    (hu : |u| ≤ 1/10000000) (hv : |v| ≤ 1/10000000) (hw : |w| ≤ 1/10000000)
    (hb : b ≤ 1 + 2*i/3 + 1/100000) :
    b + u*x + v*y + w*z ≤ 1 + tolerance x y z + 2*i/3 := by
  have step (a t : ℝ) (ha : |a| ≤ 1/10000000) : a*t ≤ 1/10000000 * |t| := by
    exact (le_abs_self _).trans ((abs_mul a t).trans_le
      (mul_le_mul_of_nonneg_right ha (abs_nonneg t)))
  unfold tolerance radius
  linarith only [hb,step u x hu,step v y hv,step w z hw]

set_option maxHeartbeats 900000 in
theorem scale_bound (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (h : RowBounds x y z i j k δ)
    (hc : 2*x+y+z+i+j+k ≤ 1849/1000) :
    |x| ≤ 3*(1+δ) ∧ |y| ≤ 3*(1+δ) ∧ |z| ≤ 3*(1+δ) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold first at h₁
  unfold second at h₂
  unfold third at h₃
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem localize (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : RowBounds x y z i j k (tolerance x y z))
    (hc : 2*x+y+z+i+j+k ≤ 1849/1000) :
    radius x y z < 10 ∧ tolerance x y z < 1/10000 ∧
    |x| < 4 ∧ |y| < 4 ∧ |z| < 4 ∧ RowBounds x y z i j k (1/10000) := by
  have he : 0 ≤ tolerance x y z := by unfold tolerance radius; positivity
  obtain ⟨hx,hy,hz⟩ := scale_bound hi hj hk he h hc
  have hr : radius x y z ≤ 9*(1+tolerance x y z) := by
    unfold radius
    linarith only [hx,hy,hz]
  have hr' : radius x y z < 10 := by
    unfold tolerance at hr
    linarith only [hr]
  have ht : tolerance x y z < 1/10000 := by
    unfold tolerance
    linarith only [hr']
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨hr',ht,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ht,hx,hy,hz,h₁,h₂,h₃]

theorem direct_cost (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : RowBounds x y z i j k (1/10000)) (hc : 2*x+y+z+i+j+k ≤ 1849/1000) :
    -115/100 < 2*x+y+z+i+j+k ∧ i+j+k < 5 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold first at h₁
  unfold second at h₂
  unfold third at h₃
  constructor <;> linarith

def candidateBox : Finset (ℤ × ℤ × ℤ) :=
  Icc (-1) 2 ×ˢ (Icc (-1) 3 ×ˢ Icc (-2) 2)

theorem candidateBox_card : candidateBox.card = 100 := by
  norm_num [candidateBox,Int.card_Icc]
  rfl

set_option maxHeartbeats 950000 in
theorem candidate_box {p q r : ℝ} {a b c : ℤ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : RowBounds (a-p) (b-q) (c-r) i j k (1/10000))
    (hc : 2*((a : ℝ)-p)+(b-q)+(c-r)+i+j+k ≤ 1849/1000) :
    (a,b,c) ∈ candidateBox := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold first at h₁
  unfold second at h₂
  unfold third at h₃
  have hx : -2 < (a : ℝ)-p ∧ (a : ℝ)-p < 2 := by constructor <;> linarith
  have hy : -2 < (b : ℝ)-q ∧ (b : ℝ)-q < 3 := by constructor <;> linarith
  have hz : -3 < (c : ℝ)-r ∧ (c : ℝ)-r < 2 := by constructor <;> linarith
  have ha : (-2 : ℤ) < a ∧ a < 3 := by
    exact_mod_cast (show (-2 : ℝ) < a ∧ (a : ℝ) < 3 from
      ⟨by linarith only [hp.1,hx.1],by linarith only [hp.2,hx.2]⟩)
  have hb : (-2 : ℤ) < b ∧ b < 4 := by
    exact_mod_cast (show (-2 : ℝ) < b ∧ (b : ℝ) < 4 from
      ⟨by linarith only [hq.1,hy.1],by linarith only [hq.2,hy.2]⟩)
  have hc' : (-3 : ℤ) < c ∧ c < 3 := by
    exact_mod_cast (show (-3 : ℝ) < c ∧ (c : ℝ) < 3 from
      ⟨by linarith only [hr.1,hz.1],by linarith only [hr.2,hz.2]⟩)
  simp only [candidateBox,mem_product,mem_Icc]
  omega

set_option maxHeartbeats 700000 in
theorem direct_rounding {p q r t : ℝ} {N : ℤ → ℤ → ℤ → ℤ}
    {a b c : ℤ} {u v w : ℕ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hm : BinaryModel t p q r N)
    (he : CountEq t p q r a b c u v w (N a b c))
    (hmax : ∀ a' b' c', Binary a' b' c' → N a' b' c' ≤ N a b c)
    (hrows : RowBounds (a-p) (b-q) (c-r) u v w (tolerance (a-p) (b-q) (c-r))) :
    (a,b,c) ∈ candidateBox ∧ radius (a-p) (b-q) (c-r) < 10 ∧ u+v+w ≤ 4 ∧
      (∃ a' b' c', Binary a' b' c' ∧ N a' b' c' = N a b c) ∧
      N a b c ∈ Icc ⌊t+315/100⌋ (⌊t+315/100⌋+2) := by
  obtain ⟨a',b',c',hb,hs⟩ := hm.lower hp hq hr
  have hle : (N a' b' c' : ℝ) ≤ (N a b c : ℝ) := by
    exact_mod_cast hmax a' b' c' hb
  have hc : 2*((a : ℝ)-p)+(b-q)+(c-r)+u+v+w ≤ 1849/1000 := by
    unfold CountEq at he
    linarith only [he,hle,hs]
  have hu := Nat.cast_nonneg (α := ℝ) u
  have hv := Nat.cast_nonneg (α := ℝ) v
  have hw := Nat.cast_nonneg (α := ℝ) w
  obtain ⟨hR,_,_,_,_,hsmall⟩ := localize hu hv hw hrows hc
  obtain ⟨hscore,hj⟩ := direct_cost hu hv hw hsmall hc
  have hj' : u+v+w < 5 := by exact_mod_cast hj
  have hupper : (N a b c : ℝ)-t < 515/100 := by
    unfold CountEq at he
    linarith only [he,hscore]
  have hpen : LowerPenalties p q r a b c u v w := by
    obtain ⟨h₁,h₂,h₃⟩ := hsmall
    refine ⟨penalty_le_iff.mpr ?_,penalty_le_iff.mpr ?_,penalty_le_iff.mpr ?_⟩ <;>
      linarith only [h₁,h₂,h₃]
  exact ⟨candidate_box hp hq hr hu hv hw hsmall hc,hR,by omega,eight_and_three hp hq hr hm he hpen hmax hupper⟩

end CoordinateLaws.Optimal.Rounding
