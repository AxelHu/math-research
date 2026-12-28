module
public import CommutingLifts.CumulantsWhole

/-!
# A tableau basis for the actual spline image on all words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open MvPolynomial Matrix ColorTable Restrictions
open scoped Classical
variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L] [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ}

omit [Fintype V] [Fintype C] [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem substitute_onto (hg : Function.Surjective g.tag) :
    Function.Surjective (g.substitute K) := by
  have he : (g.diagram K).comp (g.column K) = rename g.tag := by
    ext v
    simp [diagram,column,tag]
  intro r
  obtain ⟨p,hp⟩ := rename_surjective g.tag hg r
  exact ⟨p,(DFunLike.congr_fun he p).trans hp⟩

namespace Setting
variable (D : g.Setting s) (A : Stock V L) (π : Part s)

omit [Fintype T] in
/-- Every vector in the free span on all rows actually comes from a
single spline. There is no localization here. Surjectivity of the tag
means that each diagram retained in the coefficient ring is nonempty. -/
theorem realize_image (hg : Function.Surjective g.tag)
    (x : g.Tableau A → MvPolynomial T K) :
    ∃ f : A.Word → MvPolynomial V K, A.Spl (g.graph (Setoid.comap D.c π)) f ∧
      g.project A f = D.whole A K π *ᵥ x := by
  let B := Setoid.comap D.c π
  have hx (i) : ∃ p, g.substitute K p = x i := substitute_onto hg _
  choose p hp using hx
  let z := fun i : g.Tableau A => g.basisLift A K B i.val
  let f := ∑ i, p i • z i
  have hf : f ∈ g.inside A K B := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact (g.basisSpec A B i.val).spline
  refine ⟨f.val,hf,?_⟩
  change raw (g := g) A K f = _
  unfold f
  rw [map_sum]
  simp_rw [map_smulₛₗ,hp]
  funext y
  rw [Finset.sum_apply]
  change (∑ i, x i * D.whole A K π y i) = ∑ i, D.whole A K π y i * x i
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def image (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] := LinearMap.range (D.whole A K π).mulVecLin

theorem image_iff (hg : Function.Surjective g.tag) (y : A.Word → MvPolynomial T K) :
    y ∈ D.image A π K ↔
      ∃ f, A.Spl (g.graph (Setoid.comap D.c π)) f ∧ g.project A f = y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact D.realize_image A π hg x
  · rintro ⟨f,hf,rfl⟩
    exact D.span A π hf

/-- Free coordinates on the full image, including all non-tableau rows. -/
def chart (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    (g.Tableau A → MvPolynomial T K) ≃ₗ[MvPolynomial T K] D.image A π K :=
  LinearEquiv.ofInjective (D.whole A K π).mulVecLin (D.independent A π)

theorem chart_apply (x : g.Tableau A → MvPolynomial T K) :
    (D.chart A π K x).val = D.whole A K π *ᵥ x := rfl

end Setting
end Grid

end Cumulants

end
end CommutingLifts
