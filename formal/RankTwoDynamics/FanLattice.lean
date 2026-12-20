import RankTwoDynamics.LinearEquality

/-! A concrete continuum of incomparable points, with the symbols
0 and 1 reserved for the two extremes. We build the order separately
from its measurable structure. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross

structure Fan where
  val : ℝ

namespace Fan

def lo : Fan := ⟨0⟩

def hi : Fan := ⟨1⟩

theorem distinct : lo ≠ hi := by
  intro he
  exact zero_ne_one (congrArg val he : (0:ℝ) = 1)

instance : PartialOrder Fan where
  le x y := x = lo ∨ y = hi ∨ x = y
  le_refl x := Or.inr (Or.inr rfl)
  le_trans x y z h₁ h₂ := by
    have hn := distinct
    change x = lo ∨ y = hi ∨ x = y at h₁
    change y = lo ∨ z = hi ∨ y = z at h₂
    change x = lo ∨ z = hi ∨ x = z
    grind
  le_antisymm x y h₁ h₂ := by
    have hn := distinct
    change x = lo ∨ y = hi ∨ x = y at h₁
    change y = lo ∨ x = hi ∨ y = x at h₂
    grind

theorem le_iff {x y : Fan} : x ≤ y ↔ x = lo ∨ y = hi ∨ x = y := Iff.rfl

instance : OrderTop Fan where
  top := hi
  le_top _ := Or.inr (Or.inl rfl)

instance : OrderBot Fan where
  bot := lo
  bot_le _ := Or.inl rfl

theorem le_hi (x : Fan) : x ≤ hi := le_top

theorem lo_le (x : Fan) : lo ≤ x := bot_le

open Classical in
def meet (x y : Fan) := if x ≤ y then x else if y ≤ x then y else lo

open Classical in
def join (x y : Fan) := if x ≤ y then y else if y ≤ x then x else hi

instance : Lattice Fan where
  sup := join
  le_sup_left := by
    intro x y
    unfold join
    split_ifs with hxy hyx
    · exact hxy
    · exact le_rfl
    exact le_hi _
  le_sup_right := by
    intro x y
    unfold join
    split_ifs with hxy hyx
    · exact le_rfl
    · exact hyx
    exact le_hi _
  sup_le := by
    intro x y z hx hy
    unfold join
    split_ifs with hxy hyx
    · exact hy
    · exact hx
    simp only [le_iff] at hx hy hxy hyx ⊢
    grind
  inf := meet
  inf_le_left := by
    intro x y
    unfold meet
    split_ifs with hxy hyx
    · exact le_rfl
    · exact hyx
    exact lo_le _
  inf_le_right := by
    intro x y
    unfold meet
    split_ifs with hxy hyx
    · exact hxy
    · exact le_rfl
    exact lo_le _
  le_inf := by
    intro x y z hy hz
    unfold meet
    split_ifs with hyz hzy
    · exact hy
    · exact hz
    simp only [le_iff] at hy hz hyz hzy ⊢
    grind

open Classical in
def level (x : Fan) : ℕ := if x = lo then 0 else if x = hi then 2 else 1

def D : Dimension Fan where
  dim := level
  strict := by
    intro x y h
    have hx := h.le
    have hy := h.ne
    have hn := distinct
    rw [le_iff] at hx
    unfold level
    split_ifs <;> grind
  modular := by
    intro x y
    by_cases hxy : x ≤ y
    · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    by_cases hyx : y ≤ x
    · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx, add_comm]
    change level (meet x y) + level (join x y) = _
    have hx := (not_or.mp (mt le_iff.mpr hxy))
    have hy := (not_or.mp (mt le_iff.mpr hyx))
    simp [meet, join, hxy, hyx, level, hx.1, hy.1, (not_or.mp hx.2).1, (not_or.mp hy.2).1,
      distinct.symm]

theorem rank_two : D.dim ⊤ = 2 := by
  change level hi = 2
  simp [level, distinct.symm]

theorem inside {x : Fan} (hl : x ≠ lo) (hu : x ≠ hi) : x ∈ interiorSet D := by
  change 0 < level x ∧ level x < D.dim ⊤
  simp [rank_two, level, hl, hu]

end Fan
end LinearRate.RankTwo
