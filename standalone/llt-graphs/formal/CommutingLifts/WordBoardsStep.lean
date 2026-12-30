module
public import CommutingLifts.WordBoardsBounds

/-!
# Each incident length loses one at the linear coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial ThreeLane.Step GraphicCuts

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
  {f : R →+* S} {x : S} {K A P B : R[X]} {l : ℕ}
  [Nontrivial (R ⧸ lead f x 1)]

theorem incoming (hK : K.Monic) (dK : K.natDegree = 2) (hA : A.Monic) (hP : P.Monic)
    (h : Link (K.map f) (A.map f) (P.map f * (X-C x)) l) :
    1 ≤ l ∧ Link (K.map (reduce f x 1)) (A.map (reduce f x 1))
                        (P.map (reduce f x 1)) (l-1) := by
  let q := reduce f x 1
  obtain ⟨a,b,he,e⟩ := h
  have d : (K.map q)^a * A.map q ∣ (K.map q)^b * P.map q := by
    rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, ← Polynomial.map_mul]
    apply strip (Nat.zero_lt_one) ((hK.pow a).mul hA)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      mul_comm (X - C x), mul_assoc]
    exact e
  have c := cost (hK.map q) (by rw [hK.natDegree_map, dK]) (hA.map q) (hP.map q) d
  rw [hA.natDegree_map, hP.natDegree_map] at c
  rw [(hP.map f).natDegree_mul (monic_X_sub_C x), natDegree_X_sub_C, hA.natDegree_map,
    hP.natDegree_map] at he
  exact ⟨by omega,a,b,by rw [hA.natDegree_map, hP.natDegree_map]; omega,d⟩

theorem outgoing (hK : K.Monic) (dK : K.natDegree = 2)
    (hx : eval x (K.map f) = 0) (hP : P.Monic) (hB : B.Monic)
    (h : Link (K.map f) (P.map f * (X-C x)) (B.map f) l) :
    1 ≤ l ∧ Link (K.map (reduce f x 1)) (P.map (reduce f x 1))
                        (B.map (reduce f x 1)) (l-1) := by
  let q := reduce f x 1
  obtain ⟨a,b,he,e⟩ := h
  have g : (K^a * P).map f * (X-C x) ∣ (K^b * B).map f := by
    simpa only [Polynomial.map_mul, Polynomial.map_pow, mul_assoc] using e
  have d : (K.map q)^(a+1) * P.map q ∣ (K.map q)^b * B.map q := by
    rw [pow_succ, mul_right_comm, ← Polynomial.map_pow, ← Polynomial.map_pow,
      ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul]
    exact recover hK dK hx ((hK.pow a).mul hP) g
  have c := cost (hK.map q) (by rw [hK.natDegree_map, dK]) (hP.map q) (hB.map q) d
  rw [hP.natDegree_map, hB.natDegree_map] at c
  rw [(hP.map f).natDegree_mul (monic_X_sub_C x), natDegree_X_sub_C, hB.natDegree_map,
    hP.natDegree_map] at he
  exact ⟨by omega,a+1,b,by rw [hP.natDegree_map, hB.natDegree_map]; omega,d⟩

end WordBoards

end
end CommutingLifts
