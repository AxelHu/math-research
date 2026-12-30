module
public import CommutingLifts.BicumulantsSeries
public import CommutingLifts.BicumulantsMobius

/-!
# Bivariate polynomial identity for two partition lattices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions ChainWeight AddMonoidAlgebra
attribute [local instance] ChainWeight.partType

namespace Cover

variable {s : ℕ} {I K : Type*} [Fintype I] [Field K] (F : Cover K s I)
  (A : Scale s) (w : Part s → I → Bi)

theorem polynomial (ha : F.Away) (hw : F.Graded A w) :
    ∃ Q : Bivar, (∀ d, Q.coeff d = (finrank K (F.Top A w d) : ℤ)) ∧
      (∏ i, A.factor i) * Q = ∑ p, (weight p) • character (w p) := by
  let f : Bi → ℤ := fun d => finrank K (F.Top A w d)
  obtain ⟨N,hN⟩ := F.finite_support A w ha hw
  have hf : (Function.support f).Finite := by
    apply (Set.finite_Iic ((N,N) : Bi)).subset
    intro d hd
    have h : total d ≤ N := by
      by_contra! hn
      have := hN d hn
      exact hd (by simp [f,Module.finrank_zero_of_subsingleton])
    unfold total at h
    exact show d.1 ≤ N ∧ d.2 ≤ N from ⟨by omega,by omega⟩
  let Q : Bivar := ofCoeff (Finsupp.ofSupportFinite f hf)
  refine ⟨Q,fun _ => rfl,A.restore w Q (fun d => ?_)⟩
  exact F.rank_top A w d ha hw

end Cover

namespace Wedge
variable {h v s : ℕ} (D : Wedge h v s) {I : Type*} [Fintype I]
  (w : Part h × Part v → I → Bi)

/-- The two partition lattices carry independent Möbius weights. -/
def alternating : Bivar :=
  ∑ p : Part h, ∑ q : Part v, (weight p * weight q) • character (w (p,q))

theorem push_weights :
    (∑ p : Part s, weight p • character (w (D.split p))) = alternating w := by
  apply AddMonoidAlgebra.ext
  ext d
  simp only [alternating,coeff_sum,coeff_smul]
  simpa using D.integrate (fun x => (character (w x)).coeff d)

theorem positivity {K : Type*} [Field K] (F : Cover K s I) (A : Scale s)
    (ha : F.Away) (hw : F.Graded A (w ∘ D.split)) :
    ∃ Q : Bivar, (∀ d, 0 ≤ Q.coeff d) ∧
      (∏ i, A.factor i) * Q = alternating w := by
  obtain ⟨Q,hq,he⟩ := F.polynomial A _ ha hw
  refine ⟨Q,fun d => ?_,he.trans (D.push_weights w)⟩
  rw [hq]
  exact Int.natCast_nonneg _

end Wedge

end Bicumulants

end
end CommutingLifts
