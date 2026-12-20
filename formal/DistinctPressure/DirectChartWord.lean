import DistinctPressure.DirectSupFrame

noncomputable section

open Set Filter
open scoped Topology

namespace DistinctPressure

variable {I : Set ℝ} {ι : Type*}

namespace MarkerChart

theorem injOn (A : MarkerChart I) : InjOn A.C I := by
  intro x hx y hy hxy
  exact (A.left hx).symm.trans ((congrArg A.L hxy).trans (A.left hy))

/-- Compose local inverse germs. Only the inner chart must map the
interval into itself. -/
def comp (A B : MarkerChart I) (hb : MapsTo B.C I I) : MarkerChart I where
  C := A.C ∘ B.C
  L := B.L ∘ A.L
  analytic x hx := (A.analytic _ (hb hx)).comp (B.analytic x hx)
  invAnalytic x hx := (B.invAnalytic x hx).comp_of_eq (A.invAnalytic _ (hb hx))
    (A.left (hb hx))
  leftGerm x hx := by
    have he := (B.analytic x hx).continuousAt.eventually (A.leftGerm _ (hb hx))
    filter_upwards [he, B.leftGerm x hx] with y hy hy'
    change A.L (A.C (B.C y)) = B.C y at hy
    change B.L (A.L (A.C (B.C y))) = y
    rw [hy]
    exact hy'

end MarkerChart

/-- The innermost letter is indexed by zero. The outermost operation
is the same fixed linearizing coordinate h at every length. -/
def wordChart (h : MarkerChart I) (f : ι → MarkerChart I)
    (hm : ∀ i, MapsTo (f i).C I I) :
    ∀ n : ℕ, (Fin (n+1) → ι) → MarkerChart I
  | 0, w => h.comp (f (w 0)) (hm (w 0))
  | n+1, w => (wordChart h f hm n (fun j => w j.succ)).comp (f (w 0)) (hm (w 0))

def wordData (h : MarkerChart I) (f : ι → MarkerChart I)
    (hm : ∀ i, MapsTo (f i).C I I)
    (α β : ∀ n : ℕ, (Fin (n+1) → ι) → ℝ) (n : ℕ) (ω : ℕ → ι) : ChartData I :=
  let w := fun k : Fin (n+1) => ω k
  (wordChart h f hm n w).affineData (α n w) (β n w)

theorem continuous_wordData [TopologicalSpace ι] [DiscreteTopology ι]
    (h : MarkerChart I) (f : ι → MarkerChart I)
    (hm : ∀ i, MapsTo (f i).C I I)
    (α β : ∀ n : ℕ, (Fin (n+1) → ι) → ℝ) (n : ℕ) :
    Continuous (wordData h f hm α β n) := by
  let D := fun w : Fin (n+1) → ι =>
    (wordChart h f hm n w).affineData (α n w) (β n w)
  have hd : Continuous D := continuous_of_discreteTopology
  exact hd.comp (continuous_pi fun k => continuous_apply k.val)

end DistinctPressure
