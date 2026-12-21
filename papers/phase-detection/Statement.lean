import PhaseDetection

/-!
# Preprint 3001

Restatements at the level of permutation moments, local unitary
matrices, circle-valued factors and the projective search problem.
-/

open PhaseDetection PhaseDetection.Glue PhaseDetection.Refinement
open scoped Classical ComplexConjugate

section General

variable {F V J I : Type*} [Field F] [Fintype F] [DecidableEq F]
variable [AddCommGroup V] [Module F V] [Fintype V] [Fintype J] [Fintype I]
variable (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
variable (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (hF : ringChar F ≠ 2)
variable (inj : ∀ x y, (∀ j, L j x = L j y) → x = y)

include inj hF hψ in
example (π τ : J → Equiv.Perm I)
    (hidden : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (seen : moment L Q π τ ψ 1 ≠ moment L Q π τ ψ 0) :
    ∃ (ρ : J → Equiv.Perm I) (c : F), c ≠ 0 ∧
      (∀ X Y, Match L π ρ X Y → Match L π τ X Y) ∧
      (∀ a, moment L Q π ρ ψ a =
        Fintype.card V * (∑ t : F, ψ (a * c * t^2)) /
          (Fintype.card V : ℂ) ^ Fintype.card I) ∧
      ∀ a b, moment L Q π ρ ψ a = moment L Q π ρ ψ b ↔
        quadraticChar F a = quadraticChar F b :=
  rank_one_moment L Q π τ hF hψ inj hidden (witness_of_moment_ne seen)

include inj hF hψ in
example (hd : 2 ≤ Module.finrank F V) (hc : Connected L) (hq : ¬Hidden L Q)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hne : quadraticChar F a ≠ quadraticChar F b) :
    (∃ π τ : J → Equiv.Perm (Fin 2), moment L Q π τ ψ 1 ≠ moment L Q π τ ψ 0) ∧
    (∀ k ≤ 2, ∀ π τ : J → Equiv.Perm (Fin k), moment L Q π τ ψ a = moment L Q π τ ψ b) ∧
    (∃ π τ : J → Equiv.Perm (Fin 3), moment L Q π τ ψ a ≠ moment L Q π τ ψ b) :=
  exposed_orders inj hd hc hF hψ hq ha hb hne

include hF hψ in
example {d : ℕ} (hd : 3 ≤ d) (size : Fintype.card J + 1 = 2 * d)
    (proj : ∀ S : Finset J, S.card = d →
      Function.Bijective (fun x : V => fun j : S => L j.val x)) :
    detectionOrder L = 3 ∧ ∀ R : QuadraticForm F V, Hidden L R ∧
      ((∃ h : J → F → Circle, ∀ x, ψ (R x) = ∏ j, (h j (L j x) : ℂ)) ↔
        R ∈ Submodule.span F (Set.range fun j => QuadraticMap.linMulLin (L j) (L j))) ∧
      (∀ k ≤ 2, ∀ π τ : J → Equiv.Perm (Fin k), moment L R π τ ψ 1 = moment L R π τ ψ 0) ∧
      (¬ Local.Products L (ψ ∘ R) → ∃ π : J → Equiv.Perm (Fin 3),
        moment L R π π ψ 0 = (Fintype.card F : ℂ)^2 / ((Fintype.card F : ℂ)^d)^2 ∧
        moment L R π π ψ 1 = moment L R π π ψ 0 / Fintype.card F ∧
        moment L R π π ψ 1 ≠ moment L R π π ψ 0) :=
  MDS.Full.three_copy_theorem ⟨size, proj⟩ hd hF hψ

end General

section Classification

open PhaseDetection.Tensor

variable {p : ℕ} [Fact p.Prime] {V J D : Type*}
variable [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [Fintype J] [Nonempty J] [Fintype D]
variable (L : J → V →ₗ[ZMod p] ZMod p) (Q R : QuadraticForm (ZMod p) V)
variable (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (hp : Odd p)
variable (inj : ∀ x y, (∀ j, L j x = L j y) → x = y)
variable (hd : 2 ≤ Module.finrank (ZMod p) V) (hc : Connected L)

include inj hd hc hp hψ

example :
    (∀ k ≤ 2 * max (detectionOrder L) 3 + rows p, ∀ π τ : J → Equiv.Perm (Fin k),
      moment L Q π τ ψ 1 = moment L R π τ ψ 1) ↔
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ h : J → ZMod p → Circle, ∀ x,
      ψ (R x - u^2 * Q x) = ∏ j, (h j (L j x) : ℂ) :=
  compare_complex inj hd hc hp hψ

example :
    (∀ k ≤ (if p % 4 = 3 then 2 * max (detectionOrder L) 3 + rows p
           else 3 * max (detectionOrder L) 3 + 2 * rows p),
      ∀ π τ : J → Equiv.Perm (Fin k), ‖moment L Q π τ ψ 1‖ = ‖moment L R π τ ψ 1‖) ↔
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ h : J → ZMod p → Circle, ∀ x,
      ψ (R x - u * Q x) = ∏ j, (h j (L j x) : ℂ) :=
  compare_absolute inj hd hc hp hψ

example (h : Odd (Fintype.card D)) :
    (∃ U : J × Bool → (D → ZMod p) → (D → ZMod p) → ℂ,
       (∀ j a b, (∑ z, U j z a * conj (U j z b)) =
         @ite ℂ (b = a) (Classical.propDecidable _) 1 0) ∧
       expand (groupedRead D (doubled L)) (groupedWeight D (ψ ∘ R)) U =
       expand (groupedRead D (doubled L)) (groupedWeight D (ψ ∘ Q)) Tensor.identity) ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u^2 • Q)) :=
  grouped_odd_iff (Q := Q) (R := R) inj hd hc hp hψ D h

example [Nonempty D] (h : Even (Fintype.card D)) :
    Grouped D L ψ R Q ↔ ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u • Q)) :=
  grouped_even_iff inj hd hc hp hψ D h

example [Nonempty D] (h : Even (Fintype.card D)) :
    Grouped D L ψ R Q ↔ Agree L ψ Q R (absoluteBound L) (‖·‖) :=
  grouped_even_iff_agree inj hd hc hp hψ D h

end Classification

example {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V] (n : ℕ) :
    Search.Finds F (Set.univ : Set V) n ↔
      1 + (Fintype.card F - 1) * (Module.finrank F V - 1) ≤ n :=
  Search.adaptive_iff n

#print axioms PhaseDetection.rank_one_moment
#print axioms PhaseDetection.exposed_orders
#print axioms PhaseDetection.MDS.Full.three_copy_theorem
#print axioms PhaseDetection.Tensor.grouped_odd_iff_agree
#print axioms PhaseDetection.Tensor.grouped_even_iff_agree
#print axioms PhaseDetection.Search.adaptive_iff
#print axioms PhaseDetection.Search.width_bound
