module
public import CommutingLifts.CumulantsUniform
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# One integral choice of spline lifts for all coefficient domains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

open MvPolynomial

/-- Extension of coefficients from one integral choice of generators. -/
abbrev scalar (K : Type*) [CommRing K] {T : Type*} : MvPolynomial T ℤ →+* MvPolynomial T K :=
  MvPolynomial.map (Int.castRingHom K)

theorem scalar_self {T : Type*} (p : MvPolynomial T ℤ) : scalar ℤ p = p := by
  have h : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
  rw [scalar,h,MvPolynomial.map_id]

namespace Grid
open ColorTable
open scoped Classical

variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    (g : Grid V C T) (A : Stock V L) (K : Type*) [CommRing K]

theorem scalar_column (p : MvPolynomial V ℤ) :
    scalar K (g.column ℤ p) = g.column K (scalar K p) := by
  simpa only [rename_eq_aeval,column,diagram,scalar,Function.comp_def] using map_rename (Int.castRingHom K) g.col p

theorem scalar_diagram (p : MvPolynomial C ℤ) :
    scalar K (g.diagram ℤ p) = g.diagram K (scalar K p) := by
  simpa only [rename_eq_aeval,column,diagram,scalar,Function.comp_def] using map_rename (Int.castRingHom K) g.diag p

theorem scalar_spl {E : V → V → Prop} {f : A.Word → MvPolynomial V ℤ} (hf : A.Spl E f) :
    A.Spl E (fun y => scalar K (f y)) := by
  intro i j hij y
  obtain ⟨u,hu⟩ := hf i j hij y
  refine ⟨scalar K u,?_⟩
  rw [← map_sub,hu,map_mul]
  simp only [scalar,map_sub,MvPolynomial.map_X]

variable [Fintype V]

theorem scalar_alt (f : A.Word → MvPolynomial V ℤ) (y : A.Word) :
    scalar K (g.alt A f y) = g.alt A (fun x => scalar K (f x)) y := by
  rw [g.expand,g.expand,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,g.scalar_column]
  simp only [scalar,MvPolynomial.map_C,Int.cast_id]
  rfl

theorem scalar_denominator [Fintype C] :
    scalar K (g.denominator ℤ) = g.denominator K := by
  simp only [denominator,scalar,map_prod,map_pow,factor,map_sub,MvPolynomial.map_X]

variable [Fintype C] [IsDomain K]

theorem scalar_project {f : A.Word → MvPolynomial V ℤ} (hf : A.Spl (g.graph ⊥) f) (y : A.Word) :
    scalar K (g.project A f y) = g.project A (fun x => scalar K (f x)) y := by
  rw [project,project,← g.scalar_alt,g.recover _ (g.internal_dvd A hf y),map_mul,
    scalar_denominator,g.cancel,g.cancel,g.scalar_diagram]

variable [LinearOrder L]

theorem extend_generator {B : Setoid T} {w : A.Word} {f : A.Word → MvPolynomial V ℤ}
    (hf : g.Generator A B w f) :
    g.Generator A B w (fun y => scalar K (f y)) := by
  refine ⟨scalar_spl A K hf.spline,fun y hy => by rw [hf.early y hy,map_zero],?_,?_⟩
  · rw [hf.lead,Stock.pivot,Stock.pivot,map_prod]
    apply Finset.prod_congr rfl
    intro e _
    split
    · unfold root
      split <;> simp only [scalar,map_sub,MvPolynomial.map_X]
    · exact map_one _
  · intro h y
    have hs : A.Spl (g.graph ⊥) f :=
      fun _ _ he => hf.spline _ _ (g.graph_mono bot_le he)
    rw [← g.scalar_project A K hs,hf.bad h,map_zero]

end Grid

end Cumulants

end
end CommutingLifts
