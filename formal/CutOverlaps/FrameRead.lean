import CutOverlaps.AngleFrame
import CutOverlaps.SectionMass

/-! The mark is pulled back only once. It is a function of G
and the nonnegative letters of the tail beyond G, consistently
for all choices of W and H. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid

variable {A : Type*} [MeasurableSpace A] {b m l : ℕ}

def read (b m l : ℕ) (x : Path A) :=
  (block (b+m) l x,shift ((b+m+l:ℕ):ℤ) x)

theorem measurable_read (b m l : ℕ) :
    Measurable (read (A := A) b m l) :=
  (measurable_block _ _).prodMk (measurable_shift _)

variable {B : Set (Word A l × Path A)}

omit [MeasurableSpace A] in
theorem later_read (b m : ℕ) (tail : ∀ G, later 0 (rows B G)) :
    later 0 (read b m l ⁻¹' B) := by
  intro x y eq
  change (block (b+m) l x,shift ((b+m+l:ℕ):ℤ) x) ∈ B ↔
    (block (b+m) l y,shift ((b+m+l:ℕ):ℤ) y) ∈ B
  have same : block (b+m) l x = block (b+m) l y := by
    funext i
    apply eq
    omega
  rw [same]
  apply tail
  intro i hi
  apply eq
  omega

variable [Nonempty A]

omit [MeasurableSpace A] in
theorem place_at (u : Word A b) (x : Path A) {i : ℤ} (hi : 0 ≤ i) :
    place u x ((b:ℤ)+i) = x i := by
  have after : ¬ (b:ℤ)+i < b := by omega
  simp only [place,attach,after,if_false,future,add_sub_cancel_left,Int.toNat_of_nonneg hi]

omit [MeasurableSpace A] in
theorem frame_word (u : Word A b) (H : Word A m) (G : Word A l) (y : Path A) :
    block (b+m) l (frame u H (G,y)) = G := by
  funext i
  have high : ¬ (m:ℤ)+i.val < m := by omega
  have inside : (m:ℤ) ≤ m+i.val ∧ (m:ℤ)+i.val < ((m+l:ℕ):ℤ) := by omega
  rw [block,frame,show ((b+m:ℕ):ℤ)+i.val = (b:ℤ)+(m+i.val : ℤ) by omega,
    place_at _ _ (by omega),insertWord,splice,if_neg high]
  simp only [segment,dif_pos inside]
  simp

omit [MeasurableSpace A] in
theorem frame_after (u : Word A b) (H : Word A m) (G : Word A l) (y : Path A)
    (i : ℤ) (hi : 0 ≤ i) :
    shift ((b+m+l:ℕ):ℤ) (frame u H (G,y)) i = y i := by
  have high : ¬ i+((m+l:ℕ):ℤ) < m := by omega
  have outside : ¬ ((m:ℤ) ≤ i+((m+l:ℕ):ℤ) ∧
      i+((m+l:ℕ):ℤ) < ((m+l:ℕ):ℤ)) := by omega
  rw [shift,frame,show i+((b+m+l:ℕ):ℤ) = (b:ℤ)+(i+((m+l:ℕ):ℤ)) by omega,
    place_at _ _ (by omega),insertWord,splice,if_neg high]
  simp only [segment,dif_neg outside]
  simp

omit [MeasurableSpace A] in
theorem frame_mark (u : Word A b) (H : Word A m) (tail : ∀ G, later 0 (rows B G)) :
    frame u H ⁻¹' (read b m l ⁻¹' B) = B := by
  ext ⟨G,y⟩
  change (block (b+m) l (frame u H (G,y)),shift ((b+m+l:ℕ):ℤ) (frame u H (G,y))) ∈ B ↔
    (G,y) ∈ B
  rw [frame_word]
  exact tail G _ _ (fun i hi => frame_after u H G y i (by omega))

end CutOverlaps.Angles
