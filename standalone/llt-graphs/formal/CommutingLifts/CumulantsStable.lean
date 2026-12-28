module
public import CommutingLifts.CumulantsCumulantShift
public import CommutingLifts.CumulantsTrim

/-!
# Compatibility of shifted LLT cumulants with restriction of alphabets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid.Setting
open ColorTable Restrictions Finset Stock Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s n : ℕ}
    (D : g.Setting s)

theorem cast_weight (u : V → Fin n) :
    D.weighted (Fin.castSucc ∘ u) = D.weighted u := by
  have hv : g.Valid (Fin.castSucc ∘ u) ↔ g.Valid u := by
    constructor
    · exact fun h => ⟨fun x y e => Fin.castSucc_lt_castSucc_iff.mp (h.vert x y e),
        fun x y e => Fin.castSucc_le_castSucc_iff.mp (h.horiz x y e)⟩
    · exact fun h => ⟨fun x y e => Fin.castSucc_lt_castSucc_iff.mpr (h.vert x y e),
        fun x y e => Fin.castSucc_le_castSucc_iff.mpr (h.horiz x y e)⟩
  unfold weighted value
  simp only [hv]
  refine sum_congr rfl fun π _ => congrArg (Series.mu π • ·) ?_
  have ht : D.total π (Fin.castSucc ∘ u) = D.total π u := by
    simp only [total,attacks, Function.comp_apply,Fin.castSucc_lt_castSucc_iff]
  rw [ht]

theorem stable (n : ℕ) :
    dropLast ℤ[X] n (D.cumulant (n+1)) = D.cumulant n := by
  have ht := trim _ _ (D.cast_weight (n := n))
  rw [← D.raw_eq,← D.raw_eq,D.normalization,D.normalization,map_mul,
    MvPolynomial.killCompl_C] at ht
  exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Alternant.nonzero s)) ht

theorem stable_schur (a : Fin n → ℕ) :
    schurCoeff (pad a) (D.cumulant (n+1)) = schurCoeff a (D.cumulant n) := by
  rw [← schur_stable,stable]

end Grid.Setting

end Cumulants

end
end CommutingLifts
