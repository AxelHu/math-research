import SidonSextics

/-!
The three interfaces below use only standard types and operations.
The last two are conditional: the geometric collision witness is
an input, not an axiom or a result of this Lean development.
-/

namespace CheckedSextic
open Polynomial

theorem real_jacobian (a b c P Q R S : ℝ)
    (tail : 1000 * (1 + |a| + |b| + |c|) ≤ S)
    (sr : S < R) (rq : R ≤ Q) (gap : 1 ≤ P - Q)
    (collision :
      (P^6 + a*P^3 + b*P^2 + c*P) - (Q^6 + a*Q^3 + b*Q^2 + c*Q) =
      (R^6 + a*R^3 + b*R^2 + c*R) - (S^6 + a*S^3 + b*S^2 + c*S)) :
    let d := fun x : ℝ => 6*x^5 + (3*a)*x^2 + (2*b)*x + c
    |P + S - Q - R|^6 * P^13 ≤ 3584^6 * 112^5 * (d R - d S - d P + d Q)^6 :=
  SidonSextics.Coeff.collision_jacobian ⟨a,b,c⟩ tail sr rq gap collision

theorem residue_classes (f : ℤ → ℤ) (N : ℤ) (B : MvPolynomial (Fin 4) ℤ)
    (vanish : ∀ x y z w : ℤ, N ≤ x → N ≤ y → N ≤ z → N ≤ w →
      f x + f y = f z + f w →
      ((x = z ∧ y = w) ∨ (x = w ∧ y = z)) ∨ MvPolynomial.eval ![x,y,z,w] B = 0)
    (proper : MvPolynomial.eval₂ C (fun _ => X) B ≠ (0 : ℤ[X])) :
    ∃ M D : ℕ, ∀ p > M, p.Prime → ∃ E : Finset (ZMod p), E.card ≤ D ∧
      ∀ a : ℤ, N ≤ a → (a : ZMod p) ∉ E →
      ∀ i j k l : ℕ,
        f (a + (p : ℤ)*i) + f (a + (p : ℤ)*j) =
        f (a + (p : ℤ)*k) + f (a + (p : ℤ)*l) →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k) :=
  SidonSextics.good_progressions (f := f) (N := N) (B := B) vanish proper

theorem degree_six_reduction (a b c N : ℤ) (B : MvPolynomial (Fin 4) ℤ)
    (vanish :
      let f := fun x : ℤ => x^6 + a*x^3 + b*x^2 + c*x
      ∀ x y z w : ℤ, N ≤ x → N ≤ y → N ≤ z → N ≤ w →
        f x + f y = f z + f w →
        ((x = z ∧ y = w) ∨ (x = w ∧ y = z)) ∨ MvPolynomial.eval ![x,y,z,w] B = 0)
    (proper : MvPolynomial.eval₂ C (fun _ => X) B ≠ (0 : ℤ[X])) :
    ∃ F : ℤ[X], F.natDegree = 6 ∧ StrictMono (fun i : ℕ => F.eval (i : ℤ)) ∧
      ∀ i j k l : ℕ, F.eval (i : ℤ) + F.eval (j : ℤ) =
        F.eval (k : ℤ) + F.eval (l : ℤ) →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  refine SidonSextics.from_witness (a := a) (b := b) (c := c) (N := N) (B := B) ?_ proper
  intro x y z w hx hy hz hw eq
  apply vanish x y z w hx hy hz hw
  simpa [SidonSextics.sextic] using eq

#print axioms real_jacobian
#print axioms residue_classes
#print axioms degree_six_reduction

end CheckedSextic
