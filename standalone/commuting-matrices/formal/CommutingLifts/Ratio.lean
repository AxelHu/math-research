module
public import CommutingLifts.Boundary
public import CommutingLifts.Refinement

/-!
# The explicit coboundary comparing the two projective factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

variable {μ : Type*} [CommGroup μ] (χ : TraceData K μ)

theorem rho_pair {T L' : Matrix I I K} (ht : IsNilpotent T) (hl : Commute T L')
    (P Q D : Matrix I I K) (he : L' = P + Q + D) :
    rho χ (T*P) * rho χ (T*Q) =
       χ.psi (trace ((T*P)*(T*Q)) + trace ((T*L')*(T*D))) * rho χ (T*D) := by
  have h : T*P + T*Q = T*L' + T*D := by
    rw [he,Matrix.mul_add,Matrix.mul_add,add_assoc,matrix_twice,add_zero]
  have hx := congrArg (rho χ) h
  rw [rho_add,rho_add,rho_nilpotent χ (hl.isNilpotent_mul_right ht),one_mul] at hx
  apply mul_right_cancel (b := χ.psi (trace ((T*P)*(T*Q))))
  rw [hx,χ.psi_add]
  conv =>
    rhs
    rw [mul_right_comm, mul_right_comm _ (χ.psi (trace ((T*L')*(T*D)))),
      psi_pair,one_mul]
  rw [mul_comm]

def cochain (χ : TraceData K μ) (T U X : Matrix I I K) (G : (Matrix I I K)ˣ)
    (Y D : Matrix I I K) := rho χ (T*D) * χ.psi (w T U X G Y D)

variable {G H : (Matrix I I K)ˣ} {T U X Y V A B D E F : Matrix I I K}

theorem rho_section (ht : IsNilpotent T) (hc : Commute T H.val)
    (hd : bracket T D = move G X) (he : bracket T E = move H X)
    (hf : bracket T F = move (G*H) X) :
    let P := act H D
    let L' := P + E + F
    rho χ (T*D) * rho χ (T*E) =
      χ.psi (trace ((T*P)*(T*E)) + trace ((T*L')*(T*F))) * rho χ (T*F) := by
  dsimp only
  have hl : Commute T (act H D + E + F) := by
    have hb := composed_witness hc hd he
    apply Network.of_bracket
    rw [add_comm (act H D),bracket,mul_add,add_mul,add_add_add_comm]
    exact sum_of_eq (hb.trans hf.symm)
  rw [← rho_pair χ ht hl (act H D) E F rfl,← act_T H D hc,rho_act]

private lemma rearrange {a b g h z y v w : K}
    (he : a+b = g+h+z+y^2+v+w) : a+z = b+y^2+g+h+(v+w) := by
  apply add_right_cancel (b := b)
  rw [add_right_comm,he]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- The multiplier comparison before inserting the determinant character.
The two witnesses for G and H need not be compatible with the section:
only the three individual bracket equations are assumed. -/
theorem compare_factors
    (ht : IsNilpotent T) (hT : Chosen T U) (h : Central T U H V)
    (hd : bracket T D = move G X) (he : bracket T E = move H X)
    (hf : bracket T F = move (G*H) X) (ha : Commute T A)
    (hs : prod₂ G Y H V = prod₂ (G*H) B 1 (sqEntries A)) :
    let P := act H D
    let L' := P + E + F
    χ.psi (exponentTerm T P E L' F) * cochain χ T U X (G*H) B F =
      χ.psi (exponentTerm (replaceT T) P E L' F) * χ.psi (trace (A*X)) *
        cochain χ T U X G Y D * cochain χ T U X H V E := by
  dsimp only
  have hb := congrArg χ.psi (rearrange (compare_raw hT h hd he hf ha hs))
  rw [χ.psi_add,χ.psi_add,χ.psi_add,χ.psi_add,χ.psi_add,χ.psi_sq] at hb
  have hr := rho_section χ ht h.first hd he hf
  unfold cochain
  rw [mul_left_comm (χ.psi _) (rho _ _),hb]
  conv =>
    rhs
    rw [mul_assoc (_ * _) (rho _ _ * _),mul_mul_mul_comm (rho _ _) _ (rho _ _) _,hr]
  ac_rfl

end Multiplier

end
end CommutingLifts
