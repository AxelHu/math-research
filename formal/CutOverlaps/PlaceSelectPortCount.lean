import CutOverlaps.PlaceSelectPortReverse

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Cells Dictionary DistinctPressure.PacketGain
variable {q : Pack A} {s b E H T N : ℕ} {B : Fin s → List A} {a : List A}
    {X Y J Z : Type}
local notation "run" => RealMultipliers.word φ
open Cylinder (count_word count_prod count_positive)
variable {O C U R L : Type}
variable [Fintype X] [Nonempty X] [Fintype C] [Nonempty C] [Fintype U] [Nonempty U]
    [Fintype Z] [Nonempty Z] [Fintype O] [Nonempty O]

theorem count_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] (h : Fintype.card X ≤ Fintype.card Y) :
    Cylinder.count X ≤ Cylinder.count Y :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos one_lt_two).le

theorem Apart.count_bound [Fintype A] {M : Z → List A} {idx : Z → U}
    (t : Apart φ I M idx) (nonempty : I.Nonempty) (len : ∀ u, (M u).length ≤ b*n) :
    Cylinder.count Z ≤ Cylinder.count U + Cylinder.count (Option A) * (b*n:ℕ) := by
  rw [←count_word,←count_prod]
  let enc := fun u => (idx u,fun j : Fin (b*n) => (M u)[j.val]?)
  apply count_le (Fintype.card_le_of_injective enc _)
  intro u v eq
  obtain ⟨same,row⟩ := Prod.mk.inj eq
  have word : M u = M v := by
    apply List.ext_getElem?
    intro j
    by_cases low : j < b*n
    · exact congrFun row ⟨j,low⟩
    rw [List.getElem?_eq_none ((len u).trans (not_lt.mp low)),
      List.getElem?_eq_none ((len v).trans (not_lt.mp low))]
  obtain ⟨x,hx⟩ := nonempty
  apply t _ _ same x hx x hx
  rw [word]

namespace Pattern
variable {g : Pattern A s X Y Z O C U}
    {x : q.R → X} {e : q.R → Y} {v : q.R → O}

omit [Fintype U] [Nonempty U] in
theorem total (g : Pattern A s X Y Z O C U)
    (all : Function.Injective (fun u => (x u,e u,v u))) :
    Dictionary.price q.ν id ≤ Cylinder.count C + (Cylinder.count X + (Cylinder.count Z + Cylinder.count O)) := by
  rw [←count_prod Z,←count_prod X,←count_prod C]
  let code := fun u => (g.showPart (e u),x u,g.mid (e u),v u)
  refine (Route.choices q.ν id).trans (count_le (Fintype.card_le_of_injective code ?_))
  intro u w eq
  obtain ⟨pub,rest⟩ := Prod.mk.inj eq
  obtain ⟨target,last⟩ := Prod.mk.inj rest
  obtain ⟨mid,old⟩ := Prod.mk.inj last
  exact all (Prod.ext target (Prod.ext (g.read _ _ pub mid) old))

end Pattern
end Port

end CutOverlaps.History.Sets
