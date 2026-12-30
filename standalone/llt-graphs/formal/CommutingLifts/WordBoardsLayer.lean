module
public import CommutingLifts.WordBoardsTrees

/-!
# Lifting through a coefficient layer without a section of the quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial ThreeLane.Step GraphicCuts GraphicCuts.Shift

variable {A S : Type*} [CommRing A] [CommRing S]

def layer (f : A →+* S) (x : S) (k : ℕ) (D : AddSubgroup S) :
    AddSubgroup (A ⧸ lead f x k) :=
  (D.comap ((AddMonoidHom.mulRight (x^k)).comp f.toAddMonoidHom)).map
    (reduce f x k).toAddMonoidHom

theorem layer_up (f : A →+* S) (x : S) (k : ℕ) (D : AddSubgroup S) (a : A)
    (h : f a * x^k ∈ D) : reduce f x k a ∈ layer f x k D := ⟨a,h,rfl⟩

theorem layer_down (f : A →+* S) (x : S) (k : ℕ) (D : AddSubgroup S)
    (lo : ∀ j < k, ∀ b, f b * x^j ∈ D) (a : A) (h : reduce f x k a ∈ layer f x k D) :
    f a * x^k ∈ D := by
  obtain ⟨b,hb,e⟩ := h
  change f b * x^k ∈ D at hb
  change reduce f x k b = reduce f x k a at e
  obtain ⟨c,hc⟩ := Ideal.Quotient.eq.mp e
  rw [map_sub, sub_mul] at hc
  have t := D.sum_mem (t := range k) (f := fun i => f (c i) * x^i)
    (fun i hi => lo i (mem_range.mp hi) _)
  rw [← hc] at t
  simpa using D.sub_mem hb t

/-- To control all powers it suffices to handle the nonzero layers.
No bound on the exponents has to be supplied. -/
theorem lift_layers (f : A →+* S) (x : S) (D : AddSubgroup S)
    (h : ∀ k, lead f x k ≠ ⊤ → ∀ a : A, reduce f x k a ∈ layer f x k D) :
    ∀ k, ∀ a : A, f a * x^k ∈ D := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a
    apply layer_down f x k D ih
    by_cases hn : lead f x k = ⊤
    · have he : reduce f x k a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hn]; trivial)
      rw [he]
      exact AddSubgroup.zero_mem _
    · exact h _ hn a

theorem descend_root {f : A →+* S} {x : S} {K : A[X]} {a : A}
    (h : eval (f a) (K.map f) = 0) (k : ℕ) :
    eval (reduce f x k a) (K.map (reduce f x k)) = 0 := by
  simp only [eval_map, eval₂_at_apply] at h ⊢
  exact killed h

variable {R : Type*} [CommRing R]

theorem scalar_eq {I : Type*} (g : R →+* S) (z : I → S) :
    (MvPolynomial.eval₂Hom g z).comp MvPolynomial.C = g := by
  ext a
  simp

theorem scalar_quad {K : R[X]} (h : K.Monic) (e : K.natDegree = 2)
    (n : ℕ) [Nontrivial R] :
    (K.map (MvPolynomial.C : R →+* Form n R)).natDegree = 2 := by
  rw [h.natDegree_map, e]

end WordBoards

end
end CommutingLifts
