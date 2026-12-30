module
public import CommutingLifts.CumulantsFlagDegree
public import CommutingLifts.CumulantsLLTCumulant

/-!
# From the filtered presentation to the actual multigraph products
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace ColorTable.Counts
open Matrix Restrictions Coordinate PairTable
open scoped Classical

variable {I V K : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]
  [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] {s : ℕ}
  (T : Counts I V s) (L : (T.edges K).Rows)

theorem diagonal_formula (a b : Part s) (h : b ≤ a) (i : I) :
    (T.family L).T a b h i i =
    ∏ e, (color (T.col e.val.1) - color (T.col e.val.2) : Pol K s) ^
      (if Split a b (T.col e.val.1) (T.col e.val.2) then T.inv i e - T.shift e else 0) := by
  let D := T.edges K
  have he : L.display.step a b h i i = D.diff a b (D.extra i) := by
    apply L.display.diagonal
    change L.L a i i = D.diff a b D.shift * (L.L b i i * _)
    rw [L.diag,L.diag]
    exact D.ratio a b h i
  change T.identify K (L.display.step a b h i i) = _
  rw [he,Data.diff,map_prod]
  refine Finset.prod_congr rfl ?_
  intro e _
  rw [map_pow,T.equation]
  rfl

end ColorTable.Counts

namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s)
    (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

/-- Each pair carries the original attack count minus the chosen shift,
with signs fixed by the diagram order. Loops never cross a cut. -/
def graphProduct (u : g.Tableau A) (η : Part s) : Pol K s :=
  ∏ e : Pairs T, (color (D.c e.val.1) - color (D.c e.val.2)) ^
    (if η (D.c e.val.1) (D.c e.val.2) then 0 else
      g.attacks (A.read u.val) e - D.b e)

def graphIdeal (u : g.Tableau A) : Ideal (Pol K s) :=
  Ideal.span {r | ∃ η : Part s, Restrictions.blocks η = 2 ∧ D.graphProduct A K u η = r}

theorem graph_diag (u : g.Tableau A) (η : Part s) :
    (D.F A K).T ⊤ η le_top u u = D.graphProduct A K u η := by
  rw [F,system,Counts.diagonal_formula]
  apply Finset.prod_congr rfl
  intro e _
  change _ ^ (if Split ⊤ η (D.c e.val.1) (D.c e.val.2)
      then g.inv (A.read u.val) e - D.b e else 0) = _
  rw [g.inv_eq]
  by_cases he : η (D.c e.val.1) (D.c e.val.2)
  · rw [ite_eq_right (fun h => h.2 he),ite_eq_left he]
    rfl
  · rw [ite_eq_left (show Split ⊤ η _ _ from ⟨trivial,he⟩),ite_eq_right he]
    rfl

theorem graph_ideal (u : g.Tableau A) : (D.F A K).cutIdeal u = D.graphIdeal A K u := by
  simp only [System.cutIdeal,graphIdeal,D.graph_diag]

/-- The filtration for genuine permutation or word inventories, expressed by
the graph of the given filling. No generic matrices are assumed as input. -/
def graphLayer (u : g.Tableau A) :
    (Pol K s ⧸ D.graphIdeal A K u) ≃ₗ[Pol K s] (D.F A K).layer u :=
  (Submodule.quotEquivOfEq _ _ (D.graph_ideal A K u).symm).trans ((D.F A K).layerEquiv u)

theorem graphLayer_mk (u : g.Tableau A) (r : Pol K s) :
    (D.graphLayer A K u (Submodule.Quotient.mk r)).val = (D.F A K).leadingMap u r := rfl

omit [UniqueFactorizationMonoid K] in
theorem graph_free [IsPrincipalIdealRing K] (u : g.Tableau A) :
    Module.Finite K (Pol K s ⧸ D.graphIdeal A K u) ∧
      Module.Free K (Pol K s ⧸ D.graphIdeal A K u) := by
  rw [← D.graph_ideal]
  exact (D.F A K).cut_free u (D.w A) (g.grade _ _ _ D.ok)

omit [Fintype L] in
theorem graph_height (u : g.Tableau A) : D.w A ⊤ u =
    ∑ e : Pairs T, (g.attacks (A.read u.val) e - D.b e) := by
  simp only [w,exponent,g.inv_eq]
  apply Finset.sum_congr rfl
  intro e _
  rw [ite_eq_left (show (⊤ : Part s) (D.c e.val.1) (D.c e.val.2) from trivial)]

end Grid.Setting

end Cumulants

end
end CommutingLifts
