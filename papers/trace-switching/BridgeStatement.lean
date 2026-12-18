import TraceSwitching

open Module

namespace TraceSwitching.BridgeStatement

/-- The complete switching classification is a consequence of the
precise missing-value conclusion of the main trace-quotient theorem. -/
theorem switching {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (missing : ∀ (L : E→ₗ[K] E),
      (∀ y : E,y≠0 → Algebra.trace K E (L y/y)≠-1) → ∃ a : E,∀ y,L y=a*y)
    (ξ : E) (nx : ξ≠0) (B : LinearMap.BilinForm K E) :
    (∀ x y, x≠0 → y≠0 → x*y+ξ*algebraMap K E (B x y)≠0) ↔
      ∃ c : E,(∀ x y,B x y=Algebra.trace K E (c*x*y)) ∧
        Algebra.trace K E (ξ*c)≠-1 :=
  SwitchCorollary.classified missing ξ nx B

/-- An admissible switched product is ordinary multiplication
followed by a linear change of output. -/
theorem output {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (ξ c : E) (h : Algebra.trace K E (ξ*c)≠-1) :
    ∃ T : E ≃ₗ[K] E,∀ x y,
      T (x*y)=x*y+ξ*algebraMap K E (Algebra.trace K E (c*x*y)) :=
  SwitchCorollary.equivalent_output ξ c h

end TraceSwitching.BridgeStatement
