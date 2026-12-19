import ConditionalPowers.TransferStops
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
namespace ConditionalPowers.FirstGoodCylinders
open TransferStops
variable {I : Type*} {A : I→Type*}
abbrev Rect (A : I→Type*) := ∀ i,List (A i)
abbrev Sync (A : I→Type*) := Σ n : ℕ, ∀ i, Fin n → A i

def rectangle (v : Rect A) : Set (Addr A) := {x | ∀ i (j : Fin (v i).length), x i j = (v i).get j}
def label (n : ℕ) (x : Addr A) : ∀ i,Fin n→A i := fun i j => x i j
def fibre (w : Sync A) : Set (Addr A) := (label w.1) ⁻¹' {w.2}
def Hit (P : Set (Rect A)) (w : Sync A) : Prop := ∃ v ∈ P, fibre w ⊆ rectangle v
def First (P : Set (Rect A)) (w : Sync A) : Prop := Hit P w ∧
  ∃ x ∈ fibre w, ∀ n < w.1, ¬ Hit P ⟨n,label n x⟩

theorem contains_of_agree {m n : ℕ} {x y : Addr A}
    (hm : m≤n) (h : label n x = label n y) : label m x = label m y := by
  funext i k
  exact congrFun (congrFun h i) ⟨k,k.isLt.trans_le hm⟩

theorem disjoint_first (P : Set (Rect A)) : {w | First P w}.PairwiseDisjoint fibre := by
  intro u hu v hv huv
  apply Set.disjoint_left.mpr
  intro x hxu hxv
  have impossible {a b : Sync A} (ha : First P a) (hb : First P b)
      (hxa : x ∈ fibre a) (hxb : x ∈ fibre b) (hlt : a.1<b.1) : False := by
    obtain ⟨y,hy,hymin⟩ := hb.2
    have he : label a.1 y = a.2 := (contains_of_agree hlt.le (hy.trans hxb.symm)).trans hxa
    exact hymin _ hlt (by rw [he]; exact ha.1)
  rcases lt_trichotomy u.1 v.1 with lt | eq | gt
  · exact impossible hu hv hxu hxv lt
  · apply huv
    cases u with
    | mk n u =>
      cases v with
      | mk m v =>
        change n=m at eq
        subst m
        exact congrArg (Sigma.mk n) (hxu.symm.trans hxv)
  · exact impossible hv hu hxv hxu gt

theorem union_first [Fintype I] (P : Set (Rect A)) :
    (⋃ w : {w // First P w}, fibre w.val) = ⋃ v ∈ P, rectangle v := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v,hv,hsub⟩ := w.property.1
    exact Set.mem_iUnion₂.mpr ⟨_,hv,hsub hw⟩
  · intro hx
    obtain ⟨v,hv,hxv⟩ := Set.mem_iUnion₂.mp hx
    let n := Finset.univ.sup (fun i => (v i).length)
    have hmax (i : I) : (v i).length≤n := Finset.le_sup (f:=fun j => (v j).length) (Finset.mem_univ i)
    have hhit : Hit P ⟨n,label n x⟩ := by
      refine ⟨v,hv,?_⟩
      intro y hy i j
      exact (congrFun (congrFun hy i) ⟨j,j.isLt.trans_le (hmax i)⟩).trans (hxv i j)
    have hex : ∃ m, Hit P ⟨m,label m x⟩ := ⟨n,hhit⟩
    let m := Nat.find hex
    exact Set.mem_iUnion.mpr ⟨⟨⟨m,label m x⟩,Nat.find_spec hex,x,rfl,
      fun j hj => Nat.find_min hex hj⟩,rfl⟩

theorem measurable_fibre [Finite I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] (w : Sync A) : MeasurableSet (fibre w) := by
  have hm : Measurable (label (A:=A) w.1) := measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun k => (measurable_pi_apply (k:ℕ)).comp (measurable_pi_apply i)
  exact hm (measurableSet_singleton _)

/-- An arbitrary collection of successful product prefixes, even with different
depths on different arms, has exactly the same union as a disjoint countable
collection of genuine whole equal-depth cylinders. -/
theorem restrict_sum [Fintype I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] (μ : Measure (Addr A)) (P : Set (Rect A)) :
    μ.restrict (⋃ v ∈ P, rectangle v) = Measure.sum
      (fun w : {w : Sync A // First P w} => μ.restrict (fibre w.val)) := by
  classical
  rw [← union_first P]
  apply Measure.restrict_iUnion
  · intro a b hab
    exact disjoint_first P a.property b.property (fun e => hab (Subtype.ext e))
  · exact fun _ => measurable_fibre _
end ConditionalPowers.FirstGoodCylinders
