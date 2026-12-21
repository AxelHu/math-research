import PhaseDetection.GlueFamily
import PhaseDetection.ThreeRows

/-!
# Bounded-order classification modulo the balanced-table kernel

For a family of readouts satisfying Wiring, compare arbitrary forms at order
at least three. Smaller probe orders suffice on the hidden subspace.
All complex observations (or any odd power of them) through the two-block
bound characterize a common nonzero square scale modulo the kernel.
All absolute values (or any positive even power) through the three-block
bound characterize a common nonzero scale modulo the same kernel.
-/

namespace PhaseDetection.Glue

open Refinement

section Sufficiency

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
variable {L : J → V →ₗ[F] F} {Q R : QuadraticForm F V} {u : F}

/-- A difference in the kernel contributes no phase to any legal term. -/
theorem Invisible.moment_scale (he : Invisible L (R - u • Q)) (k : ℕ)
    (π τ : J → Equiv.Perm (Fin k)) (ψ : AddChar F ℂ) :
    moment L R π τ ψ 1 = moment L Q π τ ψ u := by
  classical
  unfold moment
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  have hd : evaluation z.val.1 z.val.2 (R - u • Q) = 0 :=
    (he k).defect_zero le_rfl z.property
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hd
  rw [one_mul]
  exact congrArg ψ hd

end Sufficiency

variable {p : ℕ} [Fact p.Prime] {V J : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable [Fintype V] {L : J → V →ₗ[ZMod p] ZMod p} {ψ : AddChar (ZMod p) ℂ}
variable {Q R : QuadraticForm (ZMod p) V} {n d : ℕ}

theorem agree_of_square {u : ZMod p} (hu : u ≠ 0)
    (he : Invisible L (R - u^2 • Q)) (bound : ℕ) :
    Agree L ψ Q R bound id := by
  intro k _ π τ
  have eq := moment_square_scale L Q π τ ψ 1 hu
  rw [one_mul] at eq
  exact eq.symm.trans (he.moment_scale k π τ ψ).symm

theorem agree_norm_of_scale {u : ZMod p} (hu : u ≠ 0)
    (he : Invisible L (R - u • Q)) (bound : ℕ) :
    Agree L ψ Q R bound (‖·‖) := by
  intro k _ π τ
  rw [he.moment_scale]
  exact norm_moment_eq L Q π τ ψ one_ne_zero hu

theorem agree_even_of_scale {u : ZMod p} (hu : u ≠ 0) (hd : Even d)
    (he : Invisible L (R - u • Q)) (bound : ℕ) :
    Agree L ψ Q R bound (· ^ d) := by
  intro k _ π τ
  rw [he.moment_scale]
  exact even_moment_eq L Q π τ ψ one_ne_zero hu hd

variable [Fintype J]

/-- Odd grouped powers give exactly a single square multiplier. -/
theorem odd_iff (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n) (hd : Odd d) :
    Agree L ψ Q R (2*n + rows p) (· ^ d) ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u^2 • Q) := by
  constructor
  · intro agree
    obtain ⟨u, hu, hs⟩ := family_of_odd hinj hodd h hψ
      (fun a : {a // Available L n a} => a.val) (fun a => a.property) hd agree
    exact ⟨u, hu, invisible_of_scale hinj h domain hn (fun a ha => hs ⟨a, ha⟩)⟩
  · rintro ⟨u, hu, he⟩ k hk π τ
    exact congrArg (· ^ d) (agree_of_square (ψ := ψ) hu he _ k hk π τ)

/-- The complex two-block theorem. -/
theorem complex_iff (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n) :
    Agree L ψ Q R (2*n + rows p) id ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u^2 • Q) := by
  simpa only [Agree, pow_one, id_eq] using
    odd_iff hinj hodd h hψ domain hn (show Odd 1 from odd_one)

/-- The absolute-value three-block theorem. -/
theorem norm_iff (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n) :
    Agree L ψ Q R (3*n + 2*rows p) (‖·‖) ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u • Q) := by
  constructor
  · intro agree
    obtain ⟨u, hu, hs⟩ := family_of_norm hinj hodd h hψ
      (fun a : {a // Available L n a} => a.val) (fun a => a.property) agree
    exact ⟨u, hu, invisible_of_scale hinj h domain hn (fun a ha => hs ⟨a, ha⟩)⟩
  · rintro ⟨u, hu, he⟩
    exact agree_norm_of_scale hu he _

/-- Any positive even grouping yields the same classification as norms. -/
theorem even_iff (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n)
    (hd : Even d) (hd0 : d ≠ 0) :
    Agree L ψ Q R (3*n + 2*rows p) (· ^ d) ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u • Q) := by
  constructor
  · intro agree
    exact (norm_iff hinj hodd h hψ domain hn).mp
      (fun k hk π τ => norm_eq_of_pow_eq hd0 (agree k hk π τ))
  · rintro ⟨u, hu, he⟩
    exact agree_even_of_scale hu hd he _

end PhaseDetection.Glue
