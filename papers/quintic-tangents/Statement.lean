import QuinticTangents

/-! External statements in standard types for representative checks.
The paper derives their hypotheses geometrically. -/

namespace CheckedTangents
open Polynomial

theorem line_test {K : Type*} [Field K] {f g E F G : K[X]} {A B : K}
    (cp : IsCoprime f g)
    (ef : E.natDegree < 2*g.natDegree) (tf : F.natDegree < 2*f.natDegree)
    (hG : G ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (eq : f^4 * E + g^4 * F = f^2 * g^2 * G * (f*C A + g*C B)) :
    A = 0 ∧ B = 0 :=
  QuinticTangents.mixed_line cp ef tf hG hf hg eq

theorem truncation {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (M : ℕ → V →ₗ[K] W) (v : ℕ → V) {ν : ℕ}
    (supp : ∀ i, ¬4 ∣ i → M i = 0) (index : ¬4 ∣ ν)
    (lower : ∀ j < ν, (∑ p ∈ Finset.antidiagonal j, M p.1 (v p.2)) = 0) :
    ∀ j ≤ ν, (∑ p ∈ Finset.antidiagonal j, M p.1 (if 4 ∣ p.2 then v p.2 else 0)) = 0 :=
  QuinticTangents.through_order M v supp index lower

theorem polar_test {K : Type*} [Field K] {g d u v F p q r s : K[X]}
    {c : ℕ} (cp : IsCoprime g d)
    (hu : u * F = p + q) (hv : v * F = r + s)
    (hp : g ∣ p) (hq : d ∣ q) (hr : g ∣ r) (hs : d ∣ s)
    (hg : g ≠ 0) (hd : d ≠ 0) (hv' : v ≠ 0)
    (huv : u.natDegree ≤ v.natDegree)
    (budget : 2 * v.natDegree + c < g.natDegree + d.natDegree)
    (pu : p.natDegree ≤ v.natDegree + c) (rv : r.natDegree ≤ v.natDegree + c)
    (small : u.natDegree + c < g.natDegree) :
    d ∣ u * F :=
  QuinticTangents.force_divisor cp hu hv hp hq hr hs hg hd hv' huv budget pu rv small

theorem final_bound {d m H y a D E : ℕ}
    (deg : m = 4*d+D) (fifth : H ≤ 5*d)
    (yz : 2*y ≤ d)
    (obstruction : 20*d + 3*E < 6*H →
      (2*H+2*y+4*a ≤ 8*d+E ∧ d ≤ 3*a+y) ∨
      2*H ≤ E+12*y ∨
      ∃ j : ℕ, d+4*j = 4*y+a ∧ j ≤ a ∧ H+15*j ≤ 16*y ∧ 20*y ≤ E+22*j) :
    (E = D → 6*H ≤ 5*m) ∧ (E = 2*D → 17*H ≤ 15*m) :=
  QuinticTangents.degree_bound deg fifth yz obstruction

#print axioms line_test
#print axioms truncation
#print axioms polar_test
#print axioms final_bound

end CheckedTangents
