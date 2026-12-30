module
public import CommutingLifts.TwistBlock

/-!
# Product rule for the Jacobi contraction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix
variable {I R : Type*} [CommRing R] [Fintype I]

/-- Contraction of three first variations against three errors,
weighted by a multiplication operator. -/
def contract (P X Y Z L M N : Matrix I I R) : R :=
  trace (P * (X*L + Y*M + Z*N))

lemma contract_pair (P : Matrix I I R) (V E : Triple I R) :
    contract P V.1 V.2.1 V.2.2 E.1 E.2.1 E.2.2 = pair (left P V) E := by
  simp only [contract,left,pair,Matrix.mul_add,trace_add,← mul_assoc]

private lemma factor_cross (A B X Y : Matrix I I R) (h : cross A B X Y = 0) :
    commutator Y A = commutator X B := by
  rw [cross] at h
  have he : commutator Y A = -commutator A Y := by simp [commutator]
  rw [he,← eq_neg_of_add_eq_zero_right h]

lemma trace_kills (P X B : Matrix I I R) (h : Commute P B) :
    trace (P * commutator X B) = 0 := by
  rw [turn_trace,turn_trace]
  simp [commutator,h.eq]

private lemma trace_residual (P B G H X L M N : Matrix I I R)
    (pb : Commute P B) (pg : Commute P G) (ph : Commute P H)
    (hj : commutator B L + commutator G M + commutator H N = 0) :
    trace (P * (commutator X B * L + commutator X G * M + commutator X H * N)) = 0 := by
  have he (A D : Matrix I I R) :
      commutator X A * D = X * commutator A D + commutator (X*D) A := by
    simp only [commutator,mul_sub,sub_mul,← mul_assoc]
    abel
  rw [he,he,he]
  have hp (S T U V W Z : Matrix I I R) :
      S+T+(U+V)+(W+Z) = (S+U+W)+(T+V+Z) := by abel
  rw [hp,← mul_add,← mul_add,hj,mul_zero,zero_add,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add,trace_kills _ _ _ pb,trace_kills _ _ _ pg,
    trace_kills _ _ _ ph,add_zero,add_zero]

/-- Product rule for the three-form. Here (A,X),(B,W) are the factors,
(G,Y),(H,Z) the two fixed slots, L the error for (G,H), M and N those
for (H,B),(B,G). The only compatibility of the errors used in the
cancellation is their cyclic Jacobi identity. -/
theorem contract_mul (P A B G H X W Y Z L M N D E : Matrix I I R)
    (pb : Commute P B) (pg : Commute P G) (ph : Commute P H)
    (hy : cross A G X Y = 0) (hz : cross A H X Z = 0)
    (hj : commutator B L + commutator G M + commutator H N = 0) :
    contract P (A*W + X*B) Y Z L (D*B + A*M) (A*N + E*B) =
      contract (P*A) W Y Z L M N + contract (P*B) X Y Z L D E := by
  have h :
      (A*W + X*B)*L + Y*(D*B + A*M) + Z*(A*N + E*B) =
      A*(W*L + Y*M + Z*N) + (B*(X*L) + (Y*D + Z*E)*B) +
      (commutator X B * L + commutator X G * M + commutator X H * N) := by
    rw [← factor_cross A G X Y hy,← factor_cross A H X Z hz]
    simp only [commutator,mul_add,add_mul,sub_mul,← mul_assoc]
    abel
  unfold contract
  rw [h,Matrix.mul_add,trace_add,trace_residual _ _ _ _ _ _ _ _ pb pg ph hj,add_zero,
    Matrix.mul_add,trace_add,← mul_assoc,add_assoc (X*L) (Y*D),
    Matrix.mul_add (P*B),trace_add,Matrix.mul_add P,trace_add,← mul_assoc P B,
    ← mul_assoc P _ B,trace_mul_cycle P _ B,← pb.eq]

def div (T E : Triple I R) : Matrix I I R :=
  commutator T.1 E.1 + commutator T.2.1 E.2.1 + commutator T.2.2 E.2.2

private lemma cyc_jacobi (B C Z : Matrix I I R) (h : Commute B C) :
    commutator B (commutator C Z) + commutator C (commutator Z B) = 0 := by
  simp only [commutator,mul_sub,sub_mul,← mul_assoc]
  rw [h.eq,mul_assoc Z B C,mul_assoc Z C B,h.eq]
  abel

lemma div_deriv {T : Triple I R} (ht : IsCommuting T) (V : Triple I R) :
    div T (deriv T V) = 0 := by
  have h₁ := cyc_jacobi T.2.1 T.2.2 V.1 ht.1
  have h₂ := cyc_jacobi T.2.2 T.1 V.2.1 ht.2.1
  have h₃ := cyc_jacobi T.1 T.2.1 V.2.2 ht.2.2
  have ha (X Y Z : Matrix I I R) :
      commutator X (Y+Z) = commutator X Y + commutator X Z := by
    simp only [commutator,mul_add,add_mul]
    abel
  simp only [div,deriv,cross,ha]
  have he := congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃
  rw [add_zero,add_zero] at he
  exact Eq.trans (by ac_rfl) he

private lemma slide (A F X Q L : Matrix I I R) (h : cross A F X Q = 0) :
    trace (F*X*L) - trace (X*(F*L)) = trace (commutator Q A * L) * (-1) := by
  rw [factor_cross A F X Q h,commutator,sub_mul,trace_sub,mul_neg_one,← mul_assoc]
  abel

theorem balanced {T V E : Triple I R} {F Q : Matrix I I R} (h : prolong T V F Q)
    (he : div T E = 0) : pair (left F V) E = pair V (left F E) := by
  apply sub_eq_zero.mp
  have hp (A B C D G H : R) : (A+B+C)-(D+G+H) = (A-D)+(B-G)+(C-H) := by abel
  simp only [pair,left]
  rw [hp,slide _ _ _ _ _ h.2.1,slide _ _ _ _ _ h.2.2.1,slide _ _ _ _ _ h.2.2.2]
  have ht (A L : Matrix I I R) :
      trace (commutator Q A * L) = trace (Q*commutator A L) := by
    rw [trace_mul_comm,← turn_trace]
  rw [ht,ht,ht,← add_mul,← add_mul,← trace_add,← trace_add,← mul_add,← mul_add]
  unfold div at he
  rw [he,mul_zero,trace_zero,zero_mul]

end Jets

end
end CommutingLifts
