import HighDegree.Twelve

/-!
# The lifted identity and its coefficient defects

The two triples of nonzero entries are on anti-diagonals 2 and 4.
-/

namespace HighDegree.Twelve

variable {K : Type*} [CommRing K] (w : K)

def lift (d : ℕ) (r : Row) (u v : K) : K :=
  val w (r 0)*v^(3*d) + val w (r 1)*u^d*v^(2*d) +
  val w (r 2)*u^(2*d)*v^d + val w (r 3)*u^(3*d)

theorem lift_eq (d : ℕ) (r : Row) (u v z : K) (h : u^d = z*v^d) :
    lift w d r u v = v^(3*d) * eval w r z := by
  simp only [lift, eval, mul_comm 2 d, mul_comm 3 d, pow_mul, h]
  ring

theorem lift_matched (hw : w^4 - w^2 + 1 = 0) (d : ℕ) (u v : K)
    (k : Fin 12) (h : u^d = w^k.val * v^d) (j : Fin 4) :
    lift w d (X (pi k j)) u v = lift w d (Y j) u v := by
  rw [lift_eq w d _ _ _ _ h, lift_eq w d (Y j) _ _ _ h, matched w hw]

def four (f : Fin 4 → C) : C := add (add (f 0) (f 1)) (add (f 2) (f 3))

def gram (F : Fin 4 → Row) (i j : Fin 4) : C :=
  four fun r => mul (F r i) (F r j)

def delta (i j : Fin 4) : C := add (gram X i j) (neg (gram Y i j))

def ideal (i j : Fin 4) : C :=
  let z : C := ⟨0,0,0,0⟩
  let a : C := ⟨18,36,18,0⟩
  let b : C := ⟨-36,-36,18,36⟩
  ![![z,z,a,z], ![z,neg (add a a),z,b], ![a,z,neg (add b b),z], ![z,b,z,z]] i j

private theorem gram_table : ∀ i j, delta i j = ideal i j := by
  decide +kernel

def fourProducts (F : Fin 4 → Row) (i j : Fin 4) : K :=
  val w (F 0 i) * val w (F 0 j) + val w (F 1 i) * val w (F 1 j) +
  (val w (F 2 i) * val w (F 2 j) + val w (F 3 i) * val w (F 3 j))

def pattern (a b : K) (i j : Fin 4) : K :=
  ![![0,0,a,0], ![0,-2*a,0,b], ![a,0,-2*b,0], ![0,b,0,0]] i j

private theorem val_ideal (hw : w^4 - w^2 + 1 = 0) :
    ∀ i j, val w (ideal i j) = pattern (18*(1+w)^2) (18*(1+w)^2*w^4) i j := by
  have ht : 18*(1+w)^2*w^4 = -36 - 36*w + 18*w^2 + 36*w^3 := by
    linear_combination (18*w^2 + 36*w + 36) * hw
  rw [ht]
  simp [Fin.forall_fin_succ, ideal, val, pattern, add, neg]
  repeat' first | constructor | ring

theorem defect_matrix (hw : w^4 - w^2 + 1 = 0) (i j : Fin 4) :
    fourProducts w X i j - fourProducts w Y i j =
      pattern (18*(1+w)^2) (18*(1+w)^2*w^4) i j := by
  have h := congrArg (val w) (gram_table i j)
  simpa only [delta, gram, four, val_add, val_neg, val_mul w hw, val_ideal w hw,
    fourProducts, sub_eq_add_neg] using h

end HighDegree.Twelve
