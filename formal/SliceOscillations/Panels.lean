import ConditionalPowers.GPMultiplicity

/-! The grid has separated source pieces. A finite union from a fixed
level is clopen relative to every fibre. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.Panels

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

variable {n : ℕ}

theorem unique {z : ℂ} {w a : Word n} (hw : z ∈ cell w) (ha : z ∈ cell a) : w = a := by
  induction n generalizing z with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let W : Word n := fun i => w i.succ
    let A : Word n := fun i => a i.succ
    obtain ⟨x,hx,rfl⟩ := hw
    obtain ⟨y,hy,eq⟩ := ha
    have sw : tiny.wordMap n W x ∈ cell W := ⟨x,hx,rfl⟩
    have sa : tiny.wordMap n A y ∈ cell A := ⟨y,hy,rfl⟩
    change tiny.step (a 0) (tiny.wordMap n A y) = tiny.step (w 0) (tiny.wordMap n W x) at eq
    have first : w 0 = a 0 := by
      by_contra ne
      exact Set.disjoint_left.mp (tiny.disjoint_first tiny_spaced ne)
        ⟨_,GPBranchCount.inside W sw,rfl⟩ ⟨_,GPBranchCount.inside A sa,eq⟩
    rw [first] at eq
    have d := tiny.similarity (a 0) (tiny.wordMap n A y) (tiny.wordMap n W x)
    rw [eq,dist_self,eq_comm,mul_eq_zero] at d
    have tail : tiny.wordMap n A y = tiny.wordMap n W x :=
      dist_eq_zero.mp (d.resolve_left (inv_ne_zero tiny.pos.ne'))
    have rest : W = A := ih sw (tail ▸ sa)
    funext i
    exact Fin.cases first (fun j => congrFun rest j) i

def panel (F : Finset (Word n)) := ⋃ w ∈ F, cell w

theorem closed (F : Finset (Word n)) : IsClosed (panel F) :=
  isClosed_biUnion_finset fun w _ => (GPConditionalSupport.compact w).isClosed

theorem contains {F : Finset (Word n)} {w : Word n} {x : ℂ} (hx : x ∈ cell w) :
    x ∈ panel F ↔ w ∈ F := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    obtain ⟨e,hc⟩ := mem_iUnion.mp ha
    exact unique hx hc ▸ e
  exact fun h => mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨h,hx⟩⟩

theorem separate (F : Finset (Word n)) (v : Circle) (y : ℝ) :
    closure (slice v y ∩ panel F) ∩ closure (slice v y ∩ (panel F)ᶜ) = ∅ := by
  classical
  let D := Finset.univ \ F
  have a : closure (slice v y ∩ panel F) ⊆ panel F :=
    closure_minimal inter_subset_right (closed F)
  have b : closure (slice v y ∩ (panel F)ᶜ) ⊆ panel D := by
    refine closure_minimal ?_ (closed D)
    rintro _ ⟨⟨⟨x,rfl⟩,_⟩,no⟩
    have here := prefix_mem (addr n x) x (fun _ => rfl)
    exact (contains here).mpr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun h => no ((contains here).mpr h)⟩)
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,hy⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (a hx)
  obtain ⟨e,hc⟩ := mem_iUnion.mp hw
  exact (Finset.mem_sdiff.mp ((contains hc).mp (b hy))).2 e

end SliceOscillations.Panels
