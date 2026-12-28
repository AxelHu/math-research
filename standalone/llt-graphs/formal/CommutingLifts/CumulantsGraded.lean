module
public import CommutingLifts.CumulantsTransition
public import CommutingLifts.CumulantsActual

/-!
# The degree on the specialized skew complex equals the shifted attack count
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [LinearOrder L] [IsDomain K] [UniqueFactorizationMonoid K]

open Restrictions PairTable Elimination
variable [Fintype L] [Fintype T] {s : ℕ}

open Degree Coordinate Matrix
variable (c : T → Clr s) (b : Pairs T → ℕ) (hb : ∀ t, b t ≤ g.minimum t)

/-- Original inversion statistic retained by a color partition, minus
the chosen pairwise shifts. -/
def exponent (π : Part s) (i : g.Tableau A) :=
  ∑ t : Pairs T, if π (c t.val.1) (c t.val.2) then g.inv (A.read i.val) t - b t else 0

omit [UniqueFactorizationMonoid K] in
theorem symbols (e) :
    (((g.tableData A c b hb).edges K).z e).IsHomogeneous 1 :=
  (isHomogeneous_X K e.val.1).sub (isHomogeneous_X K e.val.2)

theorem full_degree (π : Part s) (j : g.Tableau A) (y : A.Word) :
    let D := (g.tableData A c b hb).edges K
    (g.project A (g.basisLift A K (Setoid.comap c π) j.val).val y).IsHomogeneous
       (D.mass π D.shift + g.exponent A c b π j) := by
  let D := (g.tableData A c b hb).edges K
  let B := Setoid.comap c π
  let F := g.basisLift A K B j.val
  have hF := g.basisSpec (K := K) A B j.val
  obtain ⟨n,hn⟩ := g.projected A hF.spline (g.basisUniform A B j)
  have he : g.project A F.val j.val = D.total π (D.inv j) :=
    g.evaluated A hF j.property
  have hv : (g.project A F.val j.val).IsHomogeneous n := hn j.val
  rw [he] at hv
  have heq := hv.inj_right (D.mass_degree (g.symbols (K := K) A c b hb) π (D.inv j))
    (D.total_ne _ _)
  rw [D.shifted] at heq
  have hy := hn y
  rw [heq] at hy
  exact hy

theorem table_degree (π : Part s) :
    let D := (g.tableData A c b hb).edges K
    Degree.Graded (D.mass π D.shift) (D.weight π) ((g.actual A c b hb K).rows.L π) :=
  fun i j => g.full_degree A c b hb π j i.val

theorem grade : (g.system A c b hb K).Graded (g.exponent A c b) := by
  intro π σ h i j
  let R := (g.actual A c b hb K).rows
  let U := R.display.step π σ h
  let Y : T → Pol K s := fun t => color (c t)
  have hy (t) : (Y t).IsHomogeneous 1 := by
    unfold Y
    cases c t
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  have hs := R.step_degree (g.symbols A c b hb) (g.table_degree A c b hb) π σ h i j
  change slice (g.exponent A c b σ i) (g.exponent A c b π j) (aeval Y (U i j)) =
    aeval Y (U i j)
  rw [← Degree.specialize Y hy]
  exact congrArg (aeval Y) hs

end Grid

end Cumulants

end
end CommutingLifts
