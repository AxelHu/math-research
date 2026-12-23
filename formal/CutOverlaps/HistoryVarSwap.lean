import CutOverlaps.HistoryVarDecode

/-! Transport of the sole possible strict obstruction between two
different finite alphabets, conditional on the side messages. -/

noncomputable section
open Set Filter Topology MeasureTheory
open MobiusOverlaps.Cuts (Word Path block)
open scoped Classical InnerProductSpace
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module Guard

variable {A B : Type*} {q : Frame A} {w u : List A}
    {K : Set ℂ} {V : Submodule ℝ ℂ} {n m : ℕ} {r : Schedule A}

variable [Fintype A] {G : Set Index} {Y : Type*} {tag : B → Y}
    {x : B → Index} {W : B → List A}

open Dictionary
variable {C Z : Type*} {tag' : C → Z} {x' : C → Index} {W' : C → List A}
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [Nonempty B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Fintype C] [Nonempty C]
    {t : ℝ} {μ : Measure B} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]

omit [Nonempty B] in
theorem tag_embed {e : Y → Z} (inj : Function.Injective e) :
    label (e ∘ tag) = label tag := by
  apply Cells.ext
  intro i
  ext j
  exact inj.eq_iff

theorem swap (c : Region q K) (real : q.real) (cap : t ≤ 2)
    (low : dimH K < ENNReal.ofReal t)
    (h : Channels r (project q ⊥) G x W tag)
    (j : Channels r (project q ⊥) G x' W' tag')
    (live : ∀ i, wrapped r x W i ≠ []) (live' : ∀ i, wrapped r x' W' i ≠ [])
    (left : t * (iid μ).chi (frame q _ live).factor ≤
      entropy μ univ (label (view q ⊥ ∘ W)) (label tag))
    (right : t * (iid ν).chi (frame q _ live').factor ≤
      entropy ν univ (label (view q ⊥ ∘ W')) (label tag'))
    (first : (iid μ).score (frame q _ live).factor (frame q _ live).b V < t) :
    (iid ν).score (frame q _ live').factor (frame q _ live').b V < t := by
  letI : MeasurableSpace (B ⊕ C) := ⊤
  haveI : MeasurableSingletonClass (B ⊕ C) := ⟨fun _ => trivial⟩
  let U := Sum.elim W W'
  let X := Sum.elim x x'
  let T := Sum.map tag tag'
  have both : ∀ i, wrapped r X U i ≠ [] := Sum.rec live live'
  let a := frame q _ both
  let l : B → B ⊕ C := Sum.inl
  let m : C → B ⊕ C := Sum.inr
  have e : MeasurePreserving l μ (μ.map l) := ⟨measurable_of_finite _,rfl⟩
  have f : MeasurePreserving m ν (ν.map m) := ⟨measurable_of_finite _,rfl⟩
  haveI := Measure.isProbabilityMeasure_map e.measurable.aemeasurable (μ := μ)
  haveI := Measure.isProbabilityMeasure_map f.measurable.aemeasurable (μ := ν)
  change (iid ν).score (a.factor ∘ m) (a.b ∘ m) V < t
  rw [iid_score f]
  refine transport (c.frame both) (frame_real both real) cap low (μ.map l) (ν.map m)
    (view q ⊥ ∘ U) T ((h.sum j).recover real both) ?_ ?_ ?_
  · rw [mapped_entropy,iid_chi,←Kernel.transfer e (fun i => bits |a.factor i|)]
    change _ ≤ entropy μ univ _ (label ((Sum.inl : Y → Y ⊕ Z) ∘ tag))
    rw [tag_embed Sum.inl_injective]
    rw [iid_chi] at left
    exact left
  · rw [mapped_entropy,iid_chi,←Kernel.transfer f (fun i => bits |a.factor i|)]
    change _ ≤ entropy ν univ _ (label ((Sum.inr : Z → Y ⊕ Z) ∘ tag'))
    rw [tag_embed Sum.inr_injective]
    rw [iid_chi] at right
    exact right
  rw [←iid_score e]
  exact first

end CutOverlaps.History.Sets.Variation
