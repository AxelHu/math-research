import CoordinateLaws.EightBranches

/-! Three integer translations remove all nonbinary competitors.
The relaxed inequalities use real nonnegative penalties. Integrality
enters when a strictly better score has to gain a whole unit. -/

noncomputable section

namespace CoordinateLaws.Optimal.Rounding

def Competitive (x y z i j k : ℝ) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 2*x + y + z + i + j + k ≤ 17/20 ∧
    first x y ≤ 1001/1000 + 2*i/3 ∧
    second x y z ≤ 1001/1000 + 2*j/3 ∧
    third x y z ≤ 1001/1000 + 2*k/3

variable {x y z i j k : ℝ}

theorem Competitive.bounds (h : Competitive x y z i j k) : x < 1 ∧ -1 < y := by
  obtain ⟨hi,hj,hk,hc,h₁,h₂,h₃⟩ := h
  unfold first at h₁
  unfold second at h₂
  unfold third at h₃
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem Competitive.right (h : Competitive x y z i j k) (hx : x ≤ -1) :
    -2 < x ∧ -1 < y ∧ y < 1 ∧ -1 < z ∧ z < 1 ∧ 2 ≤ i+j+k ∧ Admits (x+1) y z 0 0 0 := by
  obtain ⟨hi,hj,hk,hc,h₁,h₂,h₃⟩ := h
  norm_num [Admits,first,second,third] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1800000 in
theorem Competitive.exchange (h : Competitive x y z i j k) (hside : 1 ≤ y ∨ z ≤ -1) :
    -1 < x ∧ x < 1 ∧ 0 < y ∧ y < 2 ∧ -2 < z ∧ z < 0 ∧ Admits x (y-1) (z+1) 0 0 0 := by
  obtain ⟨hi,hj,hk,hc,h₁,h₂,h₃⟩ := h
  norm_num [Admits,first,second,third] at *
  rcases hside with hside | hside <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
theorem Competitive.down (h : Competitive x y z i j k) (hz : 1 ≤ z) :
    -1 < x ∧ x < 1 ∧ -1 < y ∧ y < 1 ∧ z < 2 ∧ Admits x y (z-1) 1 0 0 := by
  obtain ⟨hi,hj,hk,hc,h₁,h₂,h₃⟩ := h
  norm_num [Admits,first,second,third] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem binary_coord {a : ℤ} {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hl : -1 < (a : ℝ)-p) (hu : (a : ℝ)-p < 1) : 0 ≤ a ∧ a ≤ 1 := by
  have hlo : (-1 : ℤ) < a := by
    exact_mod_cast (show (-1 : ℝ) < a by linarith only [hp.1,hl])
  have hhi : a < (2 : ℤ) := by
    exact_mod_cast (show (a : ℝ) < 2 by linarith only [hp.2,hu])
  omega

theorem binary_triple {a b c : ℤ} {p q r : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ha₁ : -1 < (a : ℝ)-p) (ha₂ : (a : ℝ)-p < 1)
    (hb₁ : -1 < (b : ℝ)-q) (hb₂ : (b : ℝ)-q < 1)
    (hc₁ : -1 < (c : ℝ)-r) (hc₂ : (c : ℝ)-r < 1) : Binary a b c := by
  obtain ⟨ha,ha'⟩ := binary_coord hp ha₁ ha₂
  obtain ⟨hb,hb'⟩ := binary_coord hq hb₁ hb₂
  exact ⟨ha,ha',hb,hb',binary_coord hr hc₁ hc₂⟩

set_option maxHeartbeats 1000000 in
theorem move_inside {a b c : ℤ} {p q r : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hout : ¬ Binary a b c)
    (h : Competitive (a-p) (b-q) (c-r) i j k) :
    Ticket p q r (2*(a : ℝ)+b+c+i+j+k) := by
  by_cases hx : (a : ℝ) - p ≤ -1
  · obtain ⟨hx',hy,hy',hz,hz',hcost,had⟩ := h.right hx
    refine ⟨a+1,b,c,0,0,0,?_,?_,?_⟩
    · apply binary_triple hp hq hr _ _ hy hy' hz hz' <;> push_cast <;> linarith
    · push_cast
      linarith
    rw [Int.cast_add,Int.cast_one,show (a : ℝ)+1-p = a-p+1 by ring]
    exact had
  by_cases hs : 1 ≤ (b : ℝ)-q ∨ (c : ℝ)-r ≤ -1
  · obtain ⟨hx₁,hx₂,hy,hy',hz,hz',had⟩ := h.exchange hs
    refine ⟨a,b-1,c+1,0,0,0,?_,?_,?_⟩
    · apply binary_triple hp hq hr hx₁ hx₂ <;> push_cast <;> linarith
    · push_cast
      linarith only [h.1,h.2.1,h.2.2.1]
    rw [Int.cast_sub,Int.cast_add,Int.cast_one,show (b : ℝ)-1-q = b-q-1 by ring,
      show (c : ℝ)+1-r = c-r+1 by ring]
    exact had
  by_cases hz : 1 ≤ (c : ℝ) - r
  · obtain ⟨hx₁,hx₂,hy,hy',hz',had⟩ := h.down hz
    refine ⟨a,b,c-1,1,0,0,?_,?_,?_⟩
    · apply binary_triple hp hq hr hx₁ hx₂ hy hy' <;> push_cast <;> linarith
    · push_cast
      linarith only [h.1,h.2.1,h.2.2.1]
    rw [Int.cast_sub,Int.cast_one,show (c : ℝ)-1-r = c-r-1 by ring]
    exact had
  obtain ⟨ha,hb⟩ := h.bounds
  push Not at hx hs hz
  exact False.elim (hout (binary_triple hp hq hr hx ha hb hs.1 hs.2 hz))

end CoordinateLaws.Optimal.Rounding
