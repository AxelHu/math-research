import HighDegree.Reconstruction

/-!
# Three values with distinct geometric critical values

Degree ten in characteristic 29. The last polynomial identity constructs
a left inverse on the critical set, independent of the determinant test.
-/

namespace HighDegree.ThreeValues

open HighDegree.Coefficients Polynomial

def poles : Coeffs := [0, 6, 20, 2, 12, 13, 28, 12, 22, 1]

def zeros : Coeffs := [16, 27, 15, 5, 20, 8, 24, 20, 27, 6, 1]

def other : Coeffs := [16, 26, 2, 24, 18, 1, 0, 18, 4, 1, 1]

def jac : Coeffs := [20, 27, 5, 25, 13, 20, 24, 17, 15, 12, 17, 8, 27, 25, 4, 13, 25, 15, 1]

def invA : Coeffs := [11, 6, 10, 22, 28, 4, 6, 18, 15, 8, 5, 10, 24, 18, 2, 5, 7, 10]

def mulA : Coeffs := [13, 22, 19, 12, 22, 28, 5, 19, 10]

def invDJ : Coeffs := [17, 24, 3, 9, 24, 25, 11, 18, 9, 4, 15, 10, 12, 7, 3, 0, 12, 15]

def mulDJ : Coeffs := [20, 11, 15, 23, 18, 0, 24, 14, 26, 15, 5, 28, 22, 9, 9, 20, 9]

def recover : Coeffs := [2, 14, 16, 19, 6, 9, 2, 4, 18, 24, 21, 11, 23, 3, 17, 28, 3, 9]

def mulRec : Coeffs :=
  [0, 16, 21, 5, 21, 12, 2, 5, 12, 14, 9, 25, 5, 9, 13, 20, 24, 19, 6,
   16, 6, 3, 22, 26, 10, 18, 8, 27, 21, 22, 22, 15, 22, 25, 27, 2, 28, 3,
   23, 2, 12, 21, 19, 3, 19, 20, 18, 5, 3, 23, 28, 18, 9, 1, 24, 15, 13,
   26, 3, 13, 20, 24, 22, 8, 23, 13, 12, 18, 16, 28, 27, 28, 3, 25, 0, 1,
   5, 10, 1, 3, 26, 22, 24, 3, 21, 10, 24, 15, 24, 13, 24, 19, 17, 23, 24,
   24, 9, 12, 19, 24, 21, 12, 5, 4, 19, 17, 11, 17, 16, 21, 10, 15, 23, 3,
   3, 18, 17, 13, 22, 9, 19, 22, 18, 18, 14, 23, 18, 10, 6, 6, 25, 28, 16,
   14, 17, 21, 3, 24, 25, 12, 26, 3, 18, 1, 11, 28, 2, 1, 16, 18, 2, 9,
   0, 14, 4, 2, 28, 11, 26, 22, 27, 9]

theorem fibers :
    same 29 (product 29 [0,1,3,4,6,11,12,13,15]) poles = true ∧
    same 29 (product 29 [5,8,9,14,16,20,21,23,25,27]) zeros = true ∧
    same 29 (product 29 [2,7,10,17,18,19,22,24,26,28]) other = true ∧
    same 29 zeros (plus other (scale 5 poles)) = true := by
  decide +kernel

theorem critical :
    same 29 (times (deriv zeros) poles) (plus jac (times zeros (deriv poles))) = true ∧
    same 29 (times invA poles) (plus [1] (times mulA jac)) = true ∧
    same 29 (times invDJ (deriv jac)) (plus [1] (times mulDJ jac)) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
theorem recover_identity :
    same 29 (lift poles zeros recover).1
      (plus (0 :: (lift poles zeros recover).2) (times mulRec jac)) = true := by
  decide +kernel

end HighDegree.ThreeValues
