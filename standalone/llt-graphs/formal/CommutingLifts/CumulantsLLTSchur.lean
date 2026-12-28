module
public import CommutingLifts.CumulantsExtraction

/-!
# Schur coefficients of the original shifted LLT cumulant in every degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open Equiv
open scoped Classical

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ}

namespace Setting


open Stock Module Polynomial Alternant
attribute [local instance] ChainWeight.partType ChainWeight.cellType
variable {n : ℕ} {a : Fin n → ℕ} (D : g.Setting s)

theorem frob_coeff {K : Type*} [Field K] {N : ℕ}
    (hn : ∀ d, N < d → Subsingleton (D.RSpace d K)) (u : V → Fin n) (d : ℕ) :
    (D.frobPoly K N u).coeff d = Alternant.rank (D.rep d K) u := by
  have ht (k) (hk : N < k) : Alternant.rank (D.rep k K) u = 0 := by
    have := hn k hk
    simp [Alternant.rank,Module.finrank_zero_of_subsingleton]
  exact congrFun (Series.reconstruct ht) d

theorem graded_schur (K : Type*) [Field K] [CharZero K] (ha : Antitone a) :
    ∃ p : ℕ[X], (X-1)^s * p.map (Nat.castRingHom ℤ) = Alternant.extract a D.alternating ∧
      ∀ d, (p.coeff d : ℤ) = Alternant.extract a (Alternant.rank (D.rep d K)) := by
  obtain ⟨N,hn⟩ := D.bounded K
  let f : (V → Fin n) → ℤ[X] := D.frobPoly K N
  have he (d) : (Alternant.extract a f).coeff d = Alternant.extract a (Alternant.rank (D.rep d K)) := by
    refine (map_extract a f (Polynomial.lcoeff ℤ d).toAddMonoidHom).trans ?_
    exact congrArg (Alternant.extract a) (funext fun u => D.frob_coeff hn u d)
  obtain ⟨p,hp⟩ := natural (Alternant.extract a f)
    (fun d => (he d).symm ▸ Alternant.schur (D.rep d K) ha)
  refine ⟨p,?_,fun d => ?_⟩
  · rw [hp]
    refine (map_extract a f (AddMonoidHom.mulLeft ((X-1)^s : ℤ[X]))).trans ?_
    exact congrArg (Alternant.extract a) (funext (D.polynomial_formula hn))
  · rw [← he,← hp,coeff_map]
    rfl

/-- All partitions, every number of variables, including the wrong
total size. The coefficient polynomial has natural coefficients. -/
theorem positive (ha : Antitone a) : Positive s (Alternant.extract a D.alternating) := by
  obtain ⟨p,hp,_⟩ := D.graded_schur ℚ ha
  exact ⟨p,hp⟩

end Setting
end Grid

end Cumulants

end
end CommutingLifts
