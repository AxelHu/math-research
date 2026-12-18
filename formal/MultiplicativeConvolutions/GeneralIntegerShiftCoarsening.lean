import MultiplicativeConvolutions.ExchangeShiftGeometry

/-! Integer fine/coarse ratios congruent to 1 modulo the number of
discrete shifts preserve every diagonal lattice boundary. -/
noncomputable section
namespace MultiplicativeConvolutions.GeneralIntegerShiftCoarsening
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical

variable {J : Type*}

def alignedGridCoarsen (q k a b : ℕ) (i : Fin q) (w : GridWord J b) : GridWord J a :=
  fun j=>clipCoordinate a (((w j).val+(k:ℤ)*(i.val:ℤ))/((q:ℤ)*(k:ℤ)+1))

theorem integer_aligned_floor_coarsening {q : ℕ} (hq : 0<q) (k : ℕ) (i : Fin q) (x : ℝ) :
    (⌊((q:ℝ)*(k:ℝ)+1)*x+(i.val:ℝ)/(q:ℝ)⌋+(k:ℤ)*(i.val:ℤ))/
      ((q:ℤ)*(k:ℤ)+1)=⌊x+(i.val:ℝ)/(q:ℝ)⌋ := by
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  let m : ℕ := q*k+1
  let s : ℝ := (i.val:ℝ)/q
  have hm : (0:ℝ)<m := by unfold m; positivity
  have hCast : (m:ℤ)=(q:ℤ)*(k:ℤ)+1 := by unfold m; push_cast; rfl
  have hCast' : (m:ℝ)=(q:ℝ)*(k:ℝ)+1 := by unfold m; push_cast; rfl
  have hA : (m:ℝ)*(x+s)=((q:ℝ)*(k:ℝ)+1)*x+s+(((k:ℤ)*(i.val:ℤ)):ℝ) := by
    unfold s
    rw [hCast']
    push_cast
    field_simp
    ring
  change (⌊((q:ℝ)*(k:ℝ)+1)*x+s⌋+(k:ℤ)*(i.val:ℤ))/((q:ℤ)*(k:ℤ)+1)=⌊x+s⌋
  rw [←hCast,←Int.floor_add_intCast]
  simp only [Int.cast_mul]
  rw [←hA,←Int.floor_div_natCast]
  congr 1
  exact mul_div_cancel_left₀ _ hm.ne'

theorem integer_aligned_grid_coarsening {q : ℕ} (hq : 0<q) (k : ℕ) (i : Fin q)
    (a b : ℕ) (y : J→ℝ)
    (hFine : ∀ j,-(b:ℝ)≤((q:ℝ)*(k:ℝ)+1)*y j+(i.val:ℝ)/q ∧
        ((q:ℝ)*(k:ℝ)+1)*y j+(i.val:ℝ)/q≤b) :
    alignedGridCoarsen q k a b i
      (floorWord b (fun j=>((q:ℝ)*(k:ℝ)+1)*y j+(i.val:ℝ)/q))=
        floorWord a (fun j=>y j+(i.val:ℝ)/q) := by
  funext j
  unfold alignedGridCoarsen
  rw [clipped_grid_matches b _ hFine j,integer_aligned_floor_coarsening hq k i (y j)]
  rfl

end MultiplicativeConvolutions.GeneralIntegerShiftCoarsening
