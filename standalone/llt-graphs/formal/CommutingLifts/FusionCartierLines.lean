module
public import CommutingLifts.FusionCartierDifference

/-!
# Polynomial line tests and specialization of a moving direction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

open scoped fwdDiff
open Polynomial

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def PolynomialLines (f : M → K) : Prop :=
  ∀ x v : M, ∃ p : K[X], ∀ t : K, f (x + t • v) = p.eval t

def DegreeAt (f : M → K) (v : M) (d : ℕ) : Prop :=
  ∀ x : M, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t : K, f (x + t • v) = p.eval t

variable {f : M → K} {v : M} {d : ℕ}

theorem diff_lines (n : ℕ) (x : M) (p : K[X]) (hp : ∀ t : K, f (x + t • v) = p.eval t)
    (a : K) :
    (fwdDiff v)^[n] f (x + a • v) =
      (fwdDiff (1 : K))^[n] (fun t => p.eval t) a := by
  induction n generalizing a with
  | zero => exact hp a
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (fwdDiff v)^[n] f (x + a • v + v) - (fwdDiff v)^[n] f (x + a • v) = _
    rw [show x + a • v + v = x + (a + 1) • v by
      rw [add_smul, one_smul, add_assoc], ih, ih]
    rfl

theorem DegreeAt.delta (hf : DegreeAt f v d) :
    (fwdDiff v)^[d+1] f = 0 := by
  funext x
  obtain ⟨p,hp,he⟩ := hf x
  have h := diff_lines (d+1) x p he 0
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)] at h
  simpa using h

theorem degree_of_delta [CharZero K] (hf : PolynomialLines f)
    (hz : (fwdDiff v)^[d+1] f = 0) : DegreeAt f v d := by
  intro x
  obtain ⟨p,hp⟩ := hf x v
  refine ⟨p,?_,hp⟩
  by_contra hle
  have h := diff_lines p.natDegree x p hp 0
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at h
  have hh : (fwdDiff v)^[p.natDegree] f = 0 := by
    rw [show p.natDegree = (p.natDegree - (d+1)) + (d+1) by omega,
      Function.iterate_add_apply, hz, delta_zero]
  rw [hh] at h
  have hn : p ≠ 0 := by
    intro he
    simp [he] at hle
  have hfac : ((p.natDegree.factorial : ℕ) : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have he : 0 = p.leadingCoeff * (p.natDegree.factorial : K) := by
    simpa using h
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) hfac he.symm

/-- Repeated difference along a direction depending linearly on a parameter
is a polynomial in that parameter. -/
theorem polynomial_delta (hf : PolynomialLines f) (n : ℕ) (x y v w : M) :
    ∃ p : K[X], ∀ t : K,
       (fwdDiff (v+t • w))^[n] f (x+t • y) = p.eval t := by
  induction n generalizing x y with
  | zero => exact hf x y
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (x+v) (y+w)
    obtain ⟨q,hq⟩ := ih x y
    refine ⟨p-q, fun t => ?_⟩
    rw [Function.iterate_succ_apply', eval_sub, ← hp, ← hq]
    unfold fwdDiff
    rw [smul_add, add_add_add_comm x (t • y) v (t • w)]

theorem degree_specialize [CharZero K] (hf : PolynomialLines f) {w : M}
    (h : ∀ t : K, t ≠ 0 → DegreeAt f (v + t • w) d) : DegreeAt f v d := by
  apply degree_of_delta hf
  funext x
  obtain ⟨p,hp⟩ := polynomial_delta hf (d+1) x 0 v w
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht
    change p.eval t = (0 : K[X]).eval t
    rw [← hp, (h t ht.2).delta, eval_zero]
    rfl
  have := hp 0
  simpa [he] using this

end FusionCartier

end
end CommutingLifts
