import MultiplicativeConvolutions.ShiftedGridBoundary

/-! Bounded coarse ambiguity for arbitrary shifted grids at two scales.
The coarse and fine grids need not nest and the shift need not agree. -/
noncomputable section
namespace MultiplicativeConvolutions.ShiftedGridCoarseLists

open Set Finset
open MultiplicativeConvolutions.CalendarGridList
open scoped Classical
variable {I : Type*} [Fintype I]

def shiftedIndex (q : ℝ) (u : I→ℝ) (x : I→ℝ) : I→ℤ :=
  fun i=>⌊q*x i+u i⌋

omit [Fintype I] in
theorem same_cell_implies_bound {q : ℝ} (u x y : I→ℝ)
    (h : shiftedIndex q u x=shiftedIndex q u y) (i : I) :
    |q*x i-q*y i|<1 := by
  have hxy : ⌊q*x i+u i⌋=⌊q*y i+u i⌋ := congrFun h i
  have hx₀ := Int.floor_le (q*x i+u i)
  have hx₁ := Int.lt_floor_add_one (q*x i+u i)
  have hy₀ := Int.floor_le (q*y i+u i)
  have hy₁ := Int.lt_floor_add_one (q*y i+u i)
  rw [hxy] at hx₀ hx₁
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem coarse_list_given_fine_index {q Q : ℝ} (hq : 0≤q) (hQ : 0<Q) (hqQ : q≤Q)
    (u v : I→ℝ) (S : Set (I→ℝ)) :
    ∃ L : (I→ℤ)→Finset (I→ℤ), (∀ b,(L b).card≤5^(Fintype.card I)) ∧
      ∀ x∈S,shiftedIndex q u x∈L (shiftedIndex Q v x) := by
  let R (b : I→ℤ) : Prop := ∃ x∈S,shiftedIndex Q v x=b
  let rep (b : I→ℤ) (h : R b) := h.choose
  let L (b : I→ℤ) : Finset (I→ℤ) :=
    if h : R b then candidates 2 (shiftedIndex q u (rep b h)) else ∅
  refine ⟨L,?_,?_⟩
  · intro b
    unfold L
    split
    · rw [candidates_card]
    · simp
  · intro x hx
    let b := shiftedIndex Q v x
    have hb : R b := ⟨x,hx,rfl⟩
    let y := rep b hb
    have hy : shiftedIndex Q v y=b := hb.choose_spec.2
    change shiftedIndex q u x∈L b
    rw [show L b=candidates 2 (shiftedIndex q u y) from dif_pos hb]
    have hbxy : shiftedIndex Q v x=shiftedIndex Q v y := hy.symm
    have hg (i : I) : |1*(q*x i+u i)-1*(q*y i+u i)|≤(1:ℕ) := by
      simp only [one_mul,Nat.cast_one]
      rw [show (q*x i+u i)-(q*y i+u i)=q*(x i-y i) by ring,abs_mul,abs_of_nonneg hq]
      have h := same_cell_implies_bound v x y hbxy i
      rw [show Q*x i-Q*y i=Q*(x i-y i) by ring,abs_mul,abs_of_pos hQ] at h
      exact (mul_le_mul_of_nonneg_right hqQ (abs_nonneg _)).trans h.le
    have he (z : I→ℝ) : gridIndex 1 (fun i=>q*z i+u i)=shiftedIndex q u z := by
      funext i
      simp [gridIndex,shiftedIndex]
    have H := gridIndex_mem_candidates 1 (fun i=>q*x i+u i) (fun i=>q*y i+u i) 1 hg
    rwa [he x,he y] at H

end MultiplicativeConvolutions.ShiftedGridCoarseLists
