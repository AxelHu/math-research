import CutOverlaps.StationaryCut

/-! A deterministic row position pulls back to an ordinary past
word and the next unobserved letters of the stationary source. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)
variable (j : Fin m)


theorem past_path (b : ℕ) (hb : b ≤ m) (x y : Path A) :
    a.read hp y ∈ (past (a.laws hp) b).atPoint (a.read hp x) ↔
    block 0 (a.pos b) y = block 0 (a.pos b) x := by
  rw [past_iff]
  constructor
  · intro e
    have g (l) (le : l ≤ b) : block 0 (a.pos l) y = block 0 (a.pos l) x := by
      induction l with
      | zero => rw [a.zero]; exact Subsingleton.elim _ _
      | succ l ih =>
        let i : Fin m := ⟨l,by omega⟩
        rw [show a.pos (l+1) = a.pos l + a.len i from a.next i]
        exact join (ih (by omega)) ((Spell.names A (a.len i)).injective (e i le))
    exact g b le_rfl
  intro e i hi
  have prior : a.pos i.val + a.len i ≤ a.pos b := by
    rw [←a.next,a.begins _ i.isLt,a.begins _ hb]
    apply sum_le_sum
    intro l _
    split
    · rename_i good
      rw [if_pos (show l.val < b by omega)]
    exact Nat.zero_le _
  exact congrArg (Spell.names A (a.len i)) (Components.subword prior e)

theorem source_segment (x : Path A) {i R : ℕ} (e : i + R ≤ a.len j) :
    block i R (Rectangle.value (a.laws hp) j (a.read hp x)) =
      block (a.pos j.val+i) R x := by
  have h : block 0 (a.len j) (Rectangle.value (a.laws hp) j (a.read hp x)) =
      block 0 (a.len j) (shift (a.pos j.val) x) := by
    rw [a.value]
    exact a.part_eq x j
  rw [Components.subword e h]
  funext l
  simp only [block,shift,Nat.cast_add]
  congr 1
  omega

theorem prefix_path {i : ℕ} (le : i ≤ a.len j) (x y : Path A) :
    a.read hp y ∈ (rowPrefix (a.laws hp) j i).atPoint (a.read hp x) ↔
    block 0 (a.pos j.val+i) y = block 0 (a.pos j.val+i) x := by
  have h z : block 0 i (Rectangle.value (a.laws hp) j (a.read hp z)) =
      block (a.pos j.val) i z := by
    simpa using a.source_segment hp j z (i := 0) (R := i) (by omega)
  change _ ∧ block 0 i (Rectangle.value (a.laws hp) j (a.read hp y)) =
    block 0 i (Rectangle.value (a.laws hp) j (a.read hp x)) ↔ _
  rw [h y,h x,a.past_path hp _ j.isLt.le]
  exact ⟨fun e => join e.1 e.2,fun e =>
    ⟨Components.subword (show 0+a.pos j.val ≤ a.pos j.val+i by omega) e,
      Components.subword le_rfl e⟩⟩

theorem suffix_path {i : ℕ} (le : i ≤ a.len j) (x : Path A) :
    a.suffixPoint s c (a.laws hp) j i (a.read hp x) =
      Natural.B s c (a.len j-i) (shift ((a.pos j.val+i:ℕ):ℤ) x) := by
  apply Natural.same_translation
  have h := a.source_segment hp j x (i := i) (R := a.len j-i) (by omega)
  funext l
  have v := congrFun h l
  simpa only [suffixLetters,block,shift,Nat.cast_zero,zero_add,add_comm] using v

end CutOverlaps.Dictionary.Layout
