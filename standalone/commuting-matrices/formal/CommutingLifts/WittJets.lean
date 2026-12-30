module
public import CommutingLifts.WeightedTriangle
public import CommutingLifts.Double

/-!
# The weighted obstruction in the actual second Witt coordinate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix WittCoordinates Multiplier

variable {I R : Type*} [CommRing R] [CharP R 2] [Fintype I] [LinearOrder I]
local notation "π₂" => residue 2 R

private lemma carry_pair {A : Matrix I I (WTwo 2 R)} (X : Matrix I I (WTwo 2 R))
    (ha : first A = 0) :
    second (trace (X*A)) = trace (sqEntries (first X) * snd A) := by
  have hz : first (X*A) = 0 := by rw [map_mul,ha,mul_zero]
  have hx (i : I) : π₂ ((X*A) i i) = 0 := congrArg (fun B => B i i) hz
  have hw : snd (X*A) = sqEntries (first X) * snd A := by
    rw [snd_mul,prod₂,ha]
    have hc : carry (first X) 0 = 0 := by ext; simp [carry]
    have hq : sqEntries (0 : Matrix I I R) = 0 := by ext; simp [sqEntries]
    rw [hc,hq,mul_zero,add_zero,add_zero]
  rw [← hw]
  simp only [Matrix.trace,diag_apply,second_sum,hx,mul_zero,Finset.sum_const_zero,add_zero,
    snd,Matrix.map_apply]

private lemma carry_bracket {A B : Matrix I I (WTwo 2 R)} (h : Commute (first A) (first B)) :
    snd (commutator A B) = defect (first A) (first B) +
      cross (sqEntries (first A)) (sqEntries (first B)) (snd A) (snd B) := by
  have he : snd (commutator A B) = snd (A*B) + snd (B*A) := by
    ext i j
    have hc : π₂ ((A*B) i j) = π₂ ((B*A) i j) := by
      change first (A*B) i j = first (B*A) i j
      rw [map_mul,map_mul,h.eq]
    simp only [commutator,snd,Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,
      second_sub,hc,CharTwo.add_self_eq_zero,mul_zero,add_zero]
  rw [he,snd_mul,snd_mul]
  simp only [prod₂,defect,cross,plus_comm]
  abel

omit [CharP R 2] [LinearOrder I] in
lemma proj_equations {S : Type*} [CommRing S] (f : S →+* R) (A : Triple I S) :
    equations (project f A) = project f (equations A) := by
  simp only [equations,project,map_comm]

private lemma second_pair {A : Triple I (WTwo 2 R)} (h : project π₂ A = 0)
    (X : Triple I (WTwo 2 R)) :
    second (pair X A) = pair (sqTriple (project π₂ X)) (project second A) := by
  have ha : first A.1 = 0 := congrArg Prod.fst h
  have hb : first A.2.1 = 0 := congrArg (fun p => p.2.1) h
  have hc : first A.2.2 = 0 := congrArg (fun p => p.2.2) h
  rw [pair,second_add,second_add,carry_pair _ ha,carry_pair _ hb,carry_pair _ hc]
  simp only [map_add,residue_trace,map_mul,ha,hb,hc,mul_zero,trace_zero,
    add_zero]
  rfl

private lemma second_equations {A : Triple I (WTwo 2 R)} (ht : IsCommuting (project π₂ A)) :
    project second (equations A) = obstruction (project π₂ A) +
      deriv (sqTriple (project π₂ A)) (project second A) :=
  Prod.ext (carry_bracket (A := A.2.1) (B := A.2.2) ht.1)
    (Prod.ext (carry_bracket (A := A.2.2) (B := A.1) ht.2.1)
      (carry_bracket (A := A.1) (B := A.2.1) ht.2.2))

/-- Arbitrary lifts in the Witt ring suffice. -/
theorem error_coordinate {A X : Triple I (WTwo 2 R)} (ht : IsCommuting (project π₂ A))
    (he : sqTriple (deriv (project π₂ A) (project π₂ X)) = 0) :
    second (pair X (equations A)) =
      pair (obstruction (project π₂ A)) (sqTriple (project π₂ X)) := by
  have h : project π₂ (equations A) = 0 := by rw [← proj_equations,equations_zero ht]
  have hv : deriv (sqTriple (project π₂ A)) (sqTriple (project π₂ X)) = 0 := by
    change deriv (project (frobenius R 2) _) (project (frobenius R 2) _) = 0
    rw [proj_deriv]
    exact he
  rw [second_pair h,second_equations ht,pair_add,pair_image hv,add_zero,pair_flip]

/-- Even over a nonreduced base, the second Witt coordinate of the
triple error is an ordinary weighted trace for square-zero deviations. -/
theorem witt_weight {J : Ideal R} (hj : J*J = ⊥)
    {A X : Triple I (WTwo 2 R)} {T V : Triple I R} (ha : project π₂ A = T)
    (hx : project π₂ X = V) (ht : IsCommuting T)
    (he : Within J (deriv T V).1) (hf : Within J (deriv T V).2.1)
    (hg : Within J (deriv T V).2.2) :
    second (pair X (equations A)) =
      pair (left (T.1*T.2.1*T.2.2) V) (deriv T V) := by
  have hw : sqTriple (deriv T V) = 0 := Prod.ext (he.squares.eq_zero hj)
    (Prod.ext (hf.squares.eq_zero hj) (hg.squares.eq_zero hj))
  subst T V
  rw [error_coordinate ht hw]
  exact weighted_trace hj ht.2.2 ht.1 ht.2.1 he hf hg

end Jets

end
end CommutingLifts
