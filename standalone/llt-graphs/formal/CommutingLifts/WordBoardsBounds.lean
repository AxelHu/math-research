module
public import CommutingLifts.ThreeLaneTop
public import CommutingLifts.GraphicCutsComparison

/-!
# Shifted monic divisibilities and lengths under changes of rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial ThreeLane.Step GraphicCuts

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {x : S}
  {K A B D : R[X]} {l m k : ℕ}

/-- We remember both exponents. This avoids negative powers in rings with
zero divisors, even for comparisons that run backwards in the tree. -/
def Link (K A B : R[X]) (l : ℕ) : Prop :=
  ∃ a b : ℕ, 2*a + A.natDegree + l = 2*b + B.natDegree ∧ K^a * A ∣ K^b * B

theorem Link.comp (h : Link K A B l) (g : Link K B D m) :
    Link K A D (l+m) := by
  obtain ⟨a,b,ha,e⟩ := h
  obtain ⟨c,d,hc,t⟩ := g
  refine ⟨c+a,b+d,by omega,?_⟩
  rw [pow_add, mul_assoc, pow_add, mul_assoc]
  apply (mul_dvd_mul_left (K^c) e).trans
  rw [mul_left_comm]
  exact mul_dvd_mul_left _ t

theorem Link.down [Nontrivial S] (hK : K.Monic) (hA : A.Monic) (hB : B.Monic)
    (h : Link (K.map f) (A.map f) (B.map f) l) (q : R →+* R ⧸ lead f x k)
    (hq : q = reduce f x k) [Nontrivial (R ⧸ lead f x k)] :
    Link (K.map q) (A.map q) (B.map q) l := by
  obtain ⟨a,b,ha,e⟩ := h
  refine ⟨a,b,?_,?_⟩
  · simpa only [hA.natDegree_map, hB.natDegree_map] using ha
  · rw [hq, ← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul,
        ← Polynomial.map_mul]
    apply descend x k ((hK.pow a).mul hA)
    simpa only [Polynomial.map_pow, Polynomial.map_mul] using e

theorem quotient (hA : A.Monic) (g : R →+* S) (hg : A.map g ∣ B.map g) :
    A.map g * (B /ₘ A).map g = B.map g := by
  rw [map_divByMonic _ hA]
  simpa only [(modByMonic_eq_zero_iff_dvd (hA.map g)).mpr hg, zero_add] using
    modByMonic_add_div (B.map g) (A.map g)

/-- Divisibility by the new root factor for a top coefficient forces
divisibility by the entire quadratic, after taking the coefficient ideal. -/
theorem recover (hK : K.Monic) (hd : K.natDegree = k+1)
    (hx : eval x (K.map f) = 0) (hA : A.Monic)
    (e : A.map f * (X - C x) ∣ B.map f) :
    (A * K).map (reduce f x k) ∣ B.map (reduce f x k) := by
  let q := reduce f x k
  have hb : A.map f ∣ B.map f := (dvd_mul_right _ _).trans e
  rw [← quotient hA f hb, (hA.map f).isRegular.left.dvd_cancel_left] at e
  rw [Polynomial.map_mul, ← quotient hA q (descend x k hA hb), (hA.map q).isRegular.left.dvd_cancel_left]
  exact full hK hd hx (dvd_iff_isRoot.mp e)

theorem cost (hK : K.Monic) (dK : K.natDegree = 2) (hA : A.Monic) (hB : B.Monic)
    [Nontrivial R] {a b : ℕ} (h : K^a * A ∣ K^b * B) :
    2*a + A.natDegree ≤ 2*b + B.natDegree := by
  have t := ((hK.pow a).mul hA).natDegree_le_of_dvd ((hK.pow b).mul hB).ne_zero h
  rw [(hK.pow a).natDegree_mul hA, (hK.pow b).natDegree_mul hB,
      hK.natDegree_pow, hK.natDegree_pow, dK] at t
  omega

end WordBoards

end
end CommutingLifts
