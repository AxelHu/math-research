import CutOverlaps.PlaceSelectCarry
import CutOverlaps.PlaceSelectChart

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

/-- Passing to a finite subalphabet inside the existing positive
semigroup, while retaining the test frame and all relevant unbounded places. -/
structure Step (D E : Finset Mat) : Prop where
  signed : ∀ X ∈ E, Signed X
  frame : Frame E
  sub : ∀ X ∈ E, X ∈ positive D
  retain : Retains D E

variable {v : Place} {D E : Finset Mat} {X Y A B : Mat}

theorem move_right (x : X ∈ positive D) (y : Y ∈ words D) : X*Y ∈ positive D := by
  rcases word_cases y with rfl|p
  · simpa using x
  exact mul_mem x p

theorem move_left (x : X ∈ words D) (y : Y ∈ positive D) : X*Y ∈ positive D := by
  rcases word_cases x with rfl|p
  · simpa using y
  exact mul_mem p y

theorem Step.pos (s : Step D E) (h : X ∈ positive E) : X ∈ positive D :=
  Subsemigroup.closure_le.mpr (fun x hx => s.sub x hx) h

theorem Step.moved (d : Frame D) (ok : ∀ Y ∈ D, Signed Y)
    (a : A ∈ positive D) (b : B ∈ words D) :
    Step D ((insert 1 D).image (fun Y => A*Y*B)) := by
  have p : ∀ W ∈ (insert 1 D).image (fun Y => A*Y*B), W ∈ positive D := by
    intro W hw
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hw
    apply move_right _ b
    apply move_right a
    rcases Finset.mem_insert.mp hy with rfl|y
    · exact one_mem _
    exact Submonoid.subset_closure y
  have ma (Y : Mat) (hY : Y ∈ D) : A*Y*B ∈ (insert 1 D).image (fun Z => A*Z*B) :=
    Finset.mem_image.mpr ⟨Y,Finset.mem_insert_of_mem hY,rfl⟩
  have u := (Signed.word ok (pos_word a)).ne
  have w := (Signed.word ok b).ne
  have signed : ∀ W ∈ (insert 1 D).image (fun Y => A*Y*B), Signed W :=
    fun W h => Signed.word ok (pos_word (p W h))
  refine ⟨signed,d.moved u w ma,p,Retains.sandwich u w signed ?_
    (fun Y h => Submonoid.subset_closure (ma Y h))⟩
  exact Submonoid.subset_closure (Finset.mem_image.mpr
    ⟨1,Finset.mem_insert_self _ _,by rw [mul_one]⟩)

theorem Chart.all (q : Chart v) (h : ∀ Y ∈ D, q.transmits Y)
    (x : X ∈ positive D) : q.transmits X := by
  induction x using Subsemigroup.closure_induction with
  | mem Y hy => exact h Y hy
  | mul _ _ _ _ x y => exact q.transmits_mul x y

end CutOverlaps.PlaceSelect
