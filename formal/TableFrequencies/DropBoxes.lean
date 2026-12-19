import TableFrequencies.StepCharges

/-! The five one-step tests give one box at anchor charge zero and four
boxes at charge one. Box bounds are inclusive and integral. -/

namespace TableFrequencies.Steps
open TableFrequencies.Grid

def t₀ : Point := ⟨S-1,S-1,S-B-1⟩
def t₁ : Point := ⟨S-B-1,-1,S-D-1⟩
def t₂ : Point := ⟨S-B-1,-A-1,S-B-1⟩
def t₃ : Point := ⟨S-B-1,S-B-1,S-2*B-1⟩
def t₄ : Point := ⟨-1,S-1,S-D-1⟩

def Box (u lo hi : Point) := Below lo u ∧ Below u hi

def InBoxes (u : Point) :=
  Box u origin t₀ ∨
  Box u ⟨0,-B,0⟩ t₁ ∨
  Box u ⟨0,-B,0⟩ t₂ ∨
  Box u ⟨0,0,-B⟩ t₃ ∨
  Box u ⟨-B,0,0⟩ t₄

theorem first_box {u : Point} (h : Five u) (hj : initial u = 0) :
    Box u origin t₀ := by
  obtain ⟨h₀,_,h₂,h₃,_⟩ := h
  have a := h₀.exclude (i := 0) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have b := h₂.exclude (i := 0) (j := 0) (k := 0) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have c := h₃.exclude (i := 0) (j := 0) (k := 0) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have hx := bill_nonneg u.x 0
  have hy := bill_nonneg u.y 0
  have hz := bill_nonneg u.z 0
  unfold initial at hj
  have hx' := (bill_zero (t := u.x)).mp (by omega)
  have hy' := (bill_zero (t := u.y)).mp (by omega)
  have hz' := (bill_zero (t := u.z)).mp (by omega)
  simp only [Box,Below,shift,t₀,origin,e₂,e₃,A,B,D,S] at a b c ⊢
  omega

theorem remaining_boxes {u : Point} (h : Five u) (hj : initial u = 1) : InBoxes u := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := h
  have a := h₁.exclude (i := 0) (j := 0) (k := 0) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have b := h₂.exclude (i := 1) (j := 0) (k := 0) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have c := h₀.exclude (i := 0) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have d := h₀.exclude (i := 0) (j := 1) (k := 1) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have e := h₃.exclude (i := 0) (j := 1) (k := 0) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have f := h₃.exclude (i := 1) (j := 0) (k := 0) (by decide) (by decide) (by decide)
    (by rw [hj]; decide)
  have hx := bill_nonneg u.x 0
  have hy := bill_nonneg u.y 0
  have hz := bill_nonneg u.z 0
  unfold initial at hj
  have hx' := (bill_le (t := u.x) (d := 0) (k := 1) (by decide)).mp (by omega)
  have hy' := (bill_le (t := u.y) (d := 0) (k := 1) (by decide)).mp (by omega)
  have hz' := (bill_le (t := u.z) (d := 0) (k := 1) (by decide)).mp (by omega)
  have hx₀ := bill_zero (t := u.x)
  have hy₀ := bill_zero (t := u.y)
  have hz₀ := bill_zero (t := u.z)
  simp only [InBoxes,Box,Below,shift,t₀,t₁,t₂,t₃,t₄,origin,e₁,e₂,e₃,A,B,D,S]
    at a b c d e f hx' hy' hz' ⊢
  omega

theorem Five.boxes {u : Point} (h : Five u) : InBoxes u := by
  have h' := h.budget
  by_cases hj : initial u = 0
  · exact Or.inl (first_box h hj)
  · exact remaining_boxes h (by omega)

end TableFrequencies.Steps
