import CutOverlaps.PastAllow

/-! At a viable prefix choose any path in the target cell as
a centre. Its pulled-back suffix is common to the entire list
test. Empty nodes need no choice. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [Nonempty A] [Fintype A] {a d : ℕ} {g : Word A a → ℝ}
    {u : Space K}

theorem permitted_tree (hu : ‖u‖ = 1) (fit : permits s c d g u)
    {k m : ℕ} (G : Set (Path A)) (time : ∀ y ∈ G, Natural.L s (m*a) y + d ≤ k)
    (w : Path A) :
    branch g (G ∩ projectedCell r norm k u w) m := by
  intro i lt x
  let E := G ∩ projectedCell r norm k u w
  by_cases live : ∃ y ∈ E, block 0 (i*a) y = block 0 (i*a) x
  · obtain ⟨y,⟨good,hit⟩,spell⟩ := live
    let v := (multiply s (i*a) y).unitaryPart.symm u
    let z := project v (Natural.code r norm (shift (i*a) y))
    refine ⟨_,fit (i*a) y z,?_⟩
    rintro t ⟨_,cell⟩ sy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have fine := (Nat.add_le_add_right (level_order r
      (Nat.mul_le_mul_right a lt.le) y) d).trans (time y good)
    exact next_allowed r norm u hu (sy.trans spell.symm) fine
      ((show (Natural.grid K).cell k (project u (Natural.code r norm t)) = _ from cell).trans
        (Eq.symm hit))
  refine ⟨∅,by simp,fun y hy e => ?_⟩
  exact (live ⟨y,hy,e⟩).elim

variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

theorem word_tail (hu : ‖u‖ = 1) (fit : permits s c d g u) (k L : ℕ) (t b : ℝ) :
    p.law.real {x | bits (p.law.real (projectedCell r norm k u x)) < t*k} ≤
      p.law.real (funded g p s L d t b k)ᶜ + tolerance b := by
  apply cheaper g p (actualGrid r norm k (⟨u,Or.inr hu⟩ : Mode K))
    (funded g p s L d t b k) (funded_meas g p s L d t b k) (k/L) (t*k) b
  · exact permitted_tree r norm hu fit _ fun _ h => h.1
  exact fun _ h => h.2

end CutOverlaps.Dictionary.Past
