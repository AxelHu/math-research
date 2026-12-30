module
public import CommutingLifts.Flow

/-!
# The triangle identity via the tensor square
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Tensor

variable [CharP K 2]

private lemma remainders {U V H : Matrix I I K} (s : U+V=H) (h : e U = e V) :
    q U H + q H V = 0 := by
  change q U U = q V V at h
  rw [← s,q_add_left,q_add_right,h,add_add_add_comm]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- The triangle formula uses only the tensor square and the second
coefficient of the characteristic polynomial. -/
theorem three_edges {a b c X Y Z : Matrix I I K}
    (hab : Commute a b) (hbc : Commute b c) (hca : Commute c a)
    (ha : bracket b Z = bracket c Y) (hb : bracket c X = bracket a Z)
    (hc : bracket a Y = bracket b X) :
    trace (defect b c * sqEntries X) + trace (defect c a * sqEntries Y) +
      trace (defect a b * sqEntries Z) = 0 := by
  have h := remainders (total_flow hbc ha hb hc) (e_triangle hab hbc hca ha hb hc)
  simp only [q_add_left,q_add_right] at h
  rw [edge hbc,edge hca,edge hab,two_flows hbc hc,two_flows hab hb,hc,hb,ha]
  refine Eq.trans ?_ h
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [LinearOrder I] in
private lemma from_delta {a b X Y : Matrix I I K} (h : delta a b X Y = 0) :
    bracket a Y = bracket b X := by
  apply Matrix.ext
  intro i j
  apply CharTwo.add_eq_zero.mp
  have he := congrArg (fun M => M i j) h
  simpa only [bracket,delta,Matrix.add_apply,Matrix.zero_apply,add_assoc,add_left_comm,
    add_comm] using he

/-- A second proof, using no diagram-matching certificate. -/
theorem tensor_trace {A X : Triple I K} (hA : IsCommuting A) (hX : tangent A X = 0) :
    pair (obstruction A) (sqTriple X) = 0 := by
  have p := congrArg Prod.fst hX
  have q' := congrArg (fun u => u.2.1) hX
  have r := congrArg (fun u => u.2.2) hX
  exact three_edges hA.2.2 hA.1 hA.2.1 (from_delta p) (from_delta q') (from_delta r)

end Tensor

end
end CommutingLifts
