import ConditionalPowers.OriginalReturnOrthogonal

/-! One genuine admissible family answers every invariant quotient
simultaneously. Coordinates are fixed before the planes, the return
times and the sample list. -/

noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation
open EntropyFromLabels FibreMeasure

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

structure Axes where
  Y : S.I → Type
  [normY : ∀ i, NormedAddCommGroup (Y i)]
  [inner : ∀ i, InnerProductSpace ℝ (Y i)]
  [finiteY : ∀ i, FiniteDimensional ℝ (Y i)]
  J : S.I → Type
  [finiteJ : ∀ i, Fintype (J i)]
  [decJ : ∀ i, DecidableEq (J i)]
  e : ∀ i, Space (S.arm i) ≃L[ℝ] Y i
  u : ∀ i, Y i ≃L[ℝ] (J i → ℝ)

attribute [instance] Axes.normY Axes.inner Axes.finiteY Axes.finiteJ Axes.decJ

structure Test where
  V : ∀ i, Submodule ℝ (Space (S.arm i))
  inv : ∀ i, Preserved (S.arm i) (V i)

variable {S}

namespace Axes
variable (A : S.Axes)

def U (i : S.I) := ‖(A.u i).toContinuousLinearMap‖ * ‖(A.e i).toContinuousLinearMap‖
def D (i : S.I) :=
  ‖(A.e i).symm.toContinuousLinearMap‖ * ‖(A.u i).symm.toContinuousLinearMap‖
def R (i : S.I) := A.U i * (S.arm i).R

def Q (i : S.I) (V : Submodule ℝ (Space (S.arm i))) :=
  orthogonal (A.e i) (A.u i) V

theorem bounds (i : S.I) (V : Submodule ℝ (Space (S.arm i))) :
    QuotientBounds V (A.Q i V) (A.U i) (A.D i) :=
  orthogonal_bounds (A.e i) (A.u i) V

def projected (B : S.Family S.labels) (i : S.I) (V : Submodule ℝ (Space (S.arm i))) :=
  (stream (B.p i)).map (A.Q i V ∘ address (B.word i))

def cost (C : ℝ) (i : S.I) := loss (A.J i) C (A.U i) (A.D i) (A.R i)

def observed {m : ℕ} (x : Fin m → S.Product) (p : Fin m → ℝ) (t : ℝ)
    (i : S.I) (V : Submodule ℝ (Space (S.arm i))) :=
  ∑ j, sh (labelMass p (fun b => grid (A.Q i V) (A.R i) t (x b i)) j)

end Axes

namespace Samples
variable {C t : ℝ} {n : S.I → ℕ} {aux : ∀ i, Fin (n i+1) → Block (S.arm i)}
    {m : ℕ} {x : Fin m → S.Product} {p : Fin m → ℝ}
    (B : S.Samples C t n aux x p)

theorem near (A : S.Axes) (ht : 1 < t) (hc : 0 ≤ C)
    (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1)
    (i : S.I) (V : Submodule ℝ (Space (S.arm i))) (inv : Preserved (S.arm i) V)
    {d : ℝ} (ed : exactLocal (A.projected B.family i V) d) :
    A.observed x p t i V ≤ (t+C)*d + A.cost C i :=
  OriginalReturnInformation.near (B.dict i) ht hc (B.law i) hp hs
    (B.sample_mass i) inv (A.bounds i V) ed

end Samples

theorem simultaneous (A : S.Axes) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < t → ∀ m : ℕ, ∀ x : Fin m → S.Product,
      (∀ b i, x b i ∈ carrier (S.arm i)) →
      ∀ p : Fin m → ℝ, (∀ b, 0 < p b) → ∑ b, p b = 1 →
        ∃ B : S.Family S.labels, S.Admissible B ∧
          ∀ i : S.I, ∀ V : Submodule ℝ (Space (S.arm i)), Preserved (S.arm i) V →
            ∀ d : ℝ, exactLocal (A.projected B i V) d →
              A.observed x p t i V ≤ (t+C)*d + A.cost C i := by
  obtain ⟨C,hc,n,aux,_,general⟩ := S.marginal_systems
  refine ⟨C,hc,?_⟩
  intro t ht m x hx p hp hs
  obtain ⟨B⟩ := general t ht m x hx p hp hs
  exact ⟨B.family,B.admissible,fun i V hi _ ed => B.near A ht hc.le hp hs i V hi ed⟩

end ConditionalPowers.OriginalReturnProducts.Sources
