module

public import PriceGrid.Rectangles
public import PriceGrid.Cuts

/-!
# Original flattenings

For the subgroup code itself the cardinal formula for a cut is the
ordinary matrix rank over any field. We prove this directly by rectangular
pasting. No primary decomposition or generic position is needed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real

variable {I : Type} {G : I → Type} [∀ i, AddCommGroup (G i)]
variable (C : AddSubgroup ((i : I) → G i)) (s : I → Prop)

abbrev Side (G : I → Type) (s : I → Prop) := (i : Subtype s) → G i.val

def side : C →+ Side G s where
  toFun x i := x.val i.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem original_rectangles : Rectangular (side C (fun i => ¬s i)) (side C s) where
  joint := by
    intro x y hl hr
    apply Subtype.ext
    funext i
    by_cases hi : s i
    · exact congrFun hr ⟨i,hi⟩
    exact congrFun hl ⟨i,hi⟩
  paste := by
    intro x y z hl hr
    refine ⟨x-y+z, ?_, ?_⟩
    · rw [map_add, map_sub, hl, sub_self, zero_add]
    · rw [map_add, map_sub, hr, sub_add_cancel]

private def displacement {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (r : X →+ Y) (x : X) : r.ker :=
  ⟨x - (Set.rangeFactorization r x).property.choose,
    AddMonoidHom.mem_ker.mpr (by
      rw [map_sub, (Set.rangeFactorization r x).property.choose_spec]
      exact sub_self _)⟩

private theorem displacement_free {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (r : X →+ Y) (x : X) (d : r.ker) : ∃! y, r y = r x ∧ displacement r y = d := by
  let u := (Set.rangeFactorization r x).property.choose
  have he (y : X) (hy : r y = r x) : (displacement r y).val = y - u := by
    have he' : Set.rangeFactorization r y = Set.rangeFactorization r x := Subtype.ext hy
    unfold displacement
    dsimp only
    exact congrArg (y - ·) (congrArg (fun a : Set.range r => a.property.choose) he')
  have hr : r (d.val + u) = r x := by
    rw [map_add, AddMonoidHom.mem_ker.mp d.property, zero_add]
    exact (Set.rangeFactorization r x).property.choose_spec
  refine ⟨d.val + u, ⟨hr,Subtype.ext ((he _ hr).trans (add_sub_cancel_right _ _))⟩, ?_⟩
  rintro y ⟨hy,hd⟩
  exact sub_eq_iff_eq_add.mp ((he y hy).symm.trans (congrArg Subtype.val hd))

theorem original_count :
    Nat.card (Rectangular.States (side C (fun i => ¬s i)) (side C s)) * Nat.card C =
    Nat.card (projected C (fun i => ¬s i)) * Nat.card (projected C s) := by
  let r := side C (fun i => ¬s i)
  let b := side C s
  have hh : Rectangular.Reads r b (displacement r) (Set.rangeFactorization b) :=
    ⟨Set.rangeFactorization_surjective, fun _ _ => Subtype.ext_iff, displacement_free r⟩
  exact (original_rectangles C s).count_words hh

variable (K : Type) [Field K]

def original : Matrix (Side G (fun i => ¬s i)) (Side G s) K :=
  Matrix.of fun a b =>
    if Rectangular.adjacent (side C (fun i => ¬s i)) (side C s) a b then 1 else 0

variable [Fintype I] [∀ i, Fintype (G i)]

theorem original_rank :
    (original C s K).rank * Nat.card C =
      Nat.card (projected C (fun i => ¬s i)) * Nat.card (projected C s) := by
  rw [← original_count C s]
  apply congrArg (· * Nat.card C)
  refine (original_rectangles C s).rank_exact _ ?_ (fun _ => 1) (fun _ => 1) ?_
  · intro a b
    simp [original]
  · intro x
    have hx : Rectangular.adjacent (side C (fun i => ¬s i)) (side C s)
        (side C (fun i => ¬s i) x) (side C s x) := ⟨x,rfl,rfl⟩
    simp [original,hx]

private theorem projected_pos (b : I → Prop) : 0 < Nat.card (projected C b) := by
  have : Nonempty (projected C b) := ⟨⟨_,(0 : C),rfl⟩⟩
  exact Nat.card_pos

theorem original_rank_pos : 0 < (original C s K).rank := by
  apply Nat.pos_of_mul_pos_right (b := Nat.card C)
  rw [original_rank]
  exact Nat.mul_pos (projected_pos C _) (projected_pos C _)

theorem original_log_rank :
    Real.log (original C s K).rank = cut C s := by
  have hp := projected_pos C
  have hr := original_rank_pos C s K
  have he := congrArg (fun n : ℕ => Real.log (n : ℝ)) (original_rank C s K)
  simp only [Nat.cast_mul] at he
  rw [log_mul (Nat.cast_ne_zero.mpr hr.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    log_mul (Nat.cast_ne_zero.mpr (hp _).ne') (Nat.cast_ne_zero.mpr (hp _).ne'),
    add_comm (log (Nat.card (projected C (fun i => ¬s i))))] at he
  rw [cut, ← Nat.card_eq_fintype_card]
  exact eq_sub_of_add_eq he

end PhasePrices.Grid
