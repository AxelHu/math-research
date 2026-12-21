import CutOverlaps.EliminationSlice

/-! Inclusion and exclusion in a cube. The loss is at
most six times the product of the two degree bounds
times the side length. Positive corner terms are dropped. -/

noncomputable section
namespace CutOverlaps.Elimination

theorem count {n d e x y z u v w : ℕ} (room : d+e ≤ n) (wide : 6*d*e ≤ n)
    (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ d) (hu : u ≤ e) (hv : v ≤ e) (hw : w ≤ e) :
    (n+1)*(n+1)*(n+1) + (n-(x+u)+1)*(n-(y+v)+1)*(n-(z+w)+1) <
      (n+1)*(n+1)*(0+1) + (n-x+1)*(n-y+1)*(n-z+1) + (n-u+1)*(n-v+1)*(n-w+1) := by
  have h : x*v+x*w+y*u+y*w+z*u+z*v ≤ 6*d*e := by
    calc
      _ ≤ d*e+d*e+d*e+d*e+d*e+d*e := by gcongr
      _ = _ := by ring
  have mixed : (n+1)*(x*v+x*w+y*u+y*w+z*u+z*v) < (n+1)*(n+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (h.trans wide)) (Nat.succ_pos _)
  have tail : 0 ≤ x*y*w + x*v*z + u*y*z + x*v*w + u*y*w + u*v*z := Nat.zero_le _
  have bx := hx.trans (Nat.le_add_right _ _ |>.trans room)
  have by' := hy.trans (Nat.le_add_right _ _ |>.trans room)
  have bz := hz.trans (Nat.le_add_right _ _ |>.trans room)
  have bu := hu.trans (Nat.le_add_left _ _ |>.trans room)
  have bv := hv.trans (Nat.le_add_left _ _ |>.trans room)
  have bw := hw.trans (Nat.le_add_left _ _ |>.trans room)
  have b1 := (Nat.add_le_add hx hu).trans room
  have b2 := (Nat.add_le_add hy hv).trans room
  have b3 := (Nat.add_le_add hz hw).trans room
  zify [bx,by',bz,bu,bv,bw,b1,b2,b3] at mixed tail ⊢
  linarith only [mixed,tail]

end CutOverlaps.Elimination
