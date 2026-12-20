import ConditionalPowers.OriginalReturnProjectionDimensions

/-! The unrestricted real infimum and supremum in the variational
expression exist. The whole-space test gives a uniform upper bound
because its quotient law is a point mass for every return family. -/

noncomputable section
open Set Real
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalReturnInformation

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Sources F}

namespace Axes
variable (A : S.Axes) (O : Set F) (G : F → Y)

def atTest (B : S.Family S.labels) (P : S.Test) : ℝ :=
  (P.rank O G : ℝ) + ∑ i, A.dimension B i (P.V i)

def price (B : S.Family S.labels) : ℝ := sInf (range (A.atTest O G B))

def value := sSup (A.price O G '' {B | S.Admissible B})

theorem price_glb (exactness : A.Exact) {B : S.Family S.labels} (ok : S.Admissible B) :
    IsGLB (range (A.atTest O G B)) (A.price O G B) := by
  apply isGLB_csInf
  · exact ⟨_,S.whole,rfl⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨P,rfl⟩
    exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
      exact_nonneg _ (A.measured exactness ok P i))

theorem price_le (exactness : A.Exact) {B : S.Family S.labels} (ok : S.Admissible B) :
    A.price O G B ≤ (S.whole.rank O G : ℝ) := by
  have h := (A.price_glb O G exactness ok).1 (mem_range_self S.whole)
  simpa only [atTest,whole,A.whole_zero,Finset.sum_const_zero,add_zero] using h

theorem value_lub (exactness : A.Exact) :
    IsLUB (A.price O G '' {B | S.Admissible B}) (A.value O G) := by
  apply isLUB_csSup
  · obtain ⟨B,h⟩ := S.exists_restricted
    exact ⟨_,B,h,rfl⟩
  · refine ⟨S.whole.rank O G,?_⟩
    rintro _ ⟨B,ok,rfl⟩
    exact A.price_le O G exactness ok

theorem score_le (exactness : A.Exact) {B : S.Family S.labels} (ok : S.Admissible B) :
    A.price O G B ≤ A.value O G :=
  (A.value_lub O G exactness).1 ⟨B,ok,rfl⟩

theorem value_nonneg (exactness : A.Exact) : 0 ≤ A.value O G := by
  obtain ⟨B,h⟩ := S.exists_restricted
  apply le_trans _ (A.score_le O G exactness h)
  apply (A.price_glb O G exactness h).2
  rintro _ ⟨P,rfl⟩
  exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
    exact_nonneg _ (A.measured exactness h P i))

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources
