module
public import CommutingLifts.JetCut

/-!
# The cubic weight at arbitrary ramification degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Polynomial Cut

variable {I K : Type*} [Field K] [Fintype I] {e : ℕ}

omit [Fintype I] in
private lemma last_zero {H : Matrix I I (W K)[X]} (h : H.map (special K) = 0) :
    last K e • H.map (Cut.reduce K e) = 0 := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,Matrix.map_apply,
    annihilator,center_reduce]
  exact congrArg (fun A => A i j) h

variable [CharP K 2]

/-- For a prime polynomial of arbitrary ramification degree, normalized
representatives of an exact relative first jet have zero obstruction at
the cubic weight. The error H in the base vanishes at the special point.
No assumption on the special value of the tangent error Y is made. -/
theorem ramified {f : (W K)[X]} (he : 0 < e) (hf : Prime f) (hs : ¬ f ∣ derivative f)
    (hm : modPoly K f = X^e) {A V H Y : Triple I (W K)[X]}
    (ha : equations A = f • H) (hv : deriv A V = f • Y)
    (hn : project (special K) H = 0) :
    let T := project (special K) A
    pair (left (T.1*T.2.1*T.2.2) (project (special K) V)) (project (special K) Y) = 0 := by
  classical
  let orderI := LinearOrder.lift' _ (Fintype.equivFin I).injective
  have hz : Cut.reduce K e f = last K e := by rw [Cut.reduce,RingHom.comp_apply,hm]; rfl
  have hh : Cut.reduce K e f • project (Cut.reduce K e) H = 0 := by
    rw [hz]
    exact Prod.ext (last_zero (H := H.1) (congrArg Prod.fst hn))
      (Prod.ext (last_zero (H := H.2.1) (congrArg (fun p => p.2.1) hn))
        (last_zero (H := H.2.2) (congrArg (fun p => p.2.2) hn)))
  have h := prime_obstruction hf hs ha hv (Cut.evaluate K e) (nil_square K e he hm)
    (Cut.reduce K e) (lift_reduce K e) hh (center K e)
    (fun x hx => (annihilator K e x).mp (by rwa [← hz]))
  rw [center_reduce,proj_weight] at h
  exact h

end Jets

end
end CommutingLifts
