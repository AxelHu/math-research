import CutOverlaps.HistoryMarkerJets
import CutOverlaps.HistoryMarkerSupport

/-! Distinct spellings alone do not suffice. The selected markers
have distinct maps in the pressure support at their common length. -/

noncomputable section
open Set Filter Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers
open Line
local notation "seg" => Line.segment

variable {A : Type*} {f : A → ℝ → ℝ}
open Pressure Pressure.Interval
open scoped Pointwise

variable (G : Generators A)
variable [Fintype A] [Nonempty A] {n s d : ℕ}

theorem separate (h : MarkerChart seg) (C : Fin s → MarkerChart seg)
    (b : Fin s → Scale.Support G.family.system n)
    (read : ∀ i, ∀ x : unitInterval, (C i).C x = h.C (↑((b i).val • x : unitInterval)))
    (ind : LinearIndependent ℝ (markerField C (@Fin.val (d+1)))) :
    Function.Injective b := by
  intro i j eq
  have same (x : ℝ) (hx : x ∈ seg) : (C i).C x = (C j).C x := by
    have e := read i ⟨x,hx⟩
    rw [eq,←read j] at e
    exact e
  have slope (x : seg) : deriv (C i).C x = deriv (C j).C x := by
    have unique := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) x x.property
    have di := ((C i).analytic _ x.property).differentiableAt.hasDerivAt.hasDerivWithinAt (s := seg)
    have dj := ((C j).analytic _ x.property).differentiableAt.hasDerivAt.hasDerivWithinAt (s := seg)
    exact (di.derivWithin unique).symm.trans ((dj.congr_of_mem same x.property).derivWithin unique)
  have fields : markerField C (@Fin.val (d+1)) (i,0) =
      markerField C (@Fin.val (d+1)) (j,0) := by
    funext x
    simp only [markerField,slope x,same _ x.property]
  exact congrArg Prod.fst (ind.injective fields)

def Family (h : MarkerChart seg) (n s d : ℕ) : Prop :=
    ∃ (b : Fin s → Scale.Support G.family.system n) (C : Fin s → MarkerChart seg),
      (∀ i, ∀ x : unitInterval, (C i).C x = h.C (↑((b i).val • x : unitInterval))) ∧
      Function.Injective b ∧
      LinearIndependent ℝ (markerField C (@Fin.val (d+1))) ∧
      ∀ l : List (Fin s), l.Nodup → (∀ i, i ∈ l) →
        JetRecognition C (@Fin.val (d+1)) l

end CutOverlaps.History.Markers
