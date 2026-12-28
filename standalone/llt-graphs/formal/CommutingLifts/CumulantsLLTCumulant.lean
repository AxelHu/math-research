module
public import CommutingLifts.CumulantsCofactor
public import CommutingLifts.CumulantsBialternant

/-!
# The normalized shifted LLT cumulant and its uniform graded characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Equiv Stock Blocks Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType ChainWeight.cellType
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ}

namespace Setting
variable {g} (D : g.Setting s)

theorem divides (n : ℕ) :
    MvPolynomial.C ((X-1)^s : ℤ[X]) ∣ D.rawLLT n := by
  rw [raw_eq]
  apply Alternant.divides
  intro u
  rw [collect_eq]
  obtain ⟨N,hn⟩ := D.bounded ℚ
  exact ⟨_,(D.polynomial_formula hn u).symm⟩

/-- The normalized shifted LLT cumulant in every finite alphabet.
The representation is uniform in n. Degrees translate to the dimensions
of the Young fixed spaces, and also give the Schur coefficients. -/
theorem llt_cumulant (K : Type*) [Field K] [CharZero K] :
    ∃ N : ℕ, (∀ d, Module.Finite K (D.RSpace d K)) ∧
      (∀ d, N < d → Subsingleton (D.RSpace d K)) ∧
      ∀ n : ℕ, ∃ F : MvPolynomial (Fin n) ℤ[X],
        D.rawLLT n = MvPolynomial.C ((X-1)^s : ℤ[X]) * F ∧
        Symmetric F ∧
        (∀ (u : V → Fin n) (d : ℕ),
          (F.coeff (expVec (freq u))).coeff d = Alternant.rank (D.rep d K) u) ∧
        (∀ r : Fin n → ℕ, (∑ i, r i) ≠ Fintype.card V → F.coeff (expVec r) = 0) ∧
        (∀ a : Fin n → ℕ, Antitone a →
          ∃ p : ℕ[X], schurCoeff a F = p.map (Nat.castRingHom ℤ) ∧
            ∀ d, (p.coeff d : ℤ) = Alternant.extract a (Alternant.rank (D.rep d K))) ∧
        vandermonde ℤ[X] n * F = ∑ a ∈ shapes (vandermonde ℤ[X] n * F),
          MvPolynomial.C (schurCoeff a F) * minor ℤ[X] a := by
  obtain ⟨N,hf,hb,hr,hc⟩ := D.LLT_product K
  refine ⟨N,hf,hb,fun n => ?_⟩
  obtain ⟨F,hF⟩ := D.divides n
  have hd := Alternant.nonzero s
  have hs := cancel_symmetric hd hF (D.symmetric n)
  refine ⟨F,hF,hs,?_,?_,?_,reconstruct hs⟩
  · intro u d
    have he := hr n u
    rw [hF,MvPolynomial.coeff_C_mul] at he
    rw [← mul_left_cancel₀ hd he,D.frob_coeff hb]
  · intro r he
    have hz := outside (D.weighted (n := n)) r he
    rw [← raw_eq,hF,MvPolynomial.coeff_C_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hd
  · intro a ha
    obtain ⟨p,hp,he⟩ := hc n a ha
    exact ⟨p,cancel_schur hd hF a hp,he⟩

end Setting
end Grid

end Cumulants

end
end CommutingLifts
