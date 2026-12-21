import CutOverlaps.PacketTransverse

/-! Independent sums with two short decoding lists. The labels on the
two factors may have arbitrary multiplicities. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {F : Type*} [MeasurableSpace F] (P : Measure F) [IsProbabilityMeasure P]

theorem wiring (A X G Y O : Cells F) {a b : ℝ} (ind : Separate P G A)
    (reads : A.refines X) (g : entropy P Set.univ G (A.pair O) ≤ a)
    (x : entropy P Set.univ X (O.pair Y) ≤ b) :
    entropy P Set.univ X (blank F) +
      (entropy P Set.univ G (blank F) - entropy P Set.univ Y (blank F)) - (a+b) ≤
      entropy P Set.univ O (blank F) := by
  have e := ind.zero
  rw [cmi,pair_unit] at e
  have l := balance P Set.univ O (blank F) X
  rw [pair_unit,pair_unit] at l
  have r : O.refines (blank F) := by
    intro x
    rw [blank_at]
    exact Set.subset_univ _
  linarith only [e,l,g,x,Shared.signal P G A O,Shared.signal P X O Y,
    entropy_mono P MeasurableSet.univ O reads,entropy_mono P MeasurableSet.univ Y r]

variable [MeasurableSingletonClass F] [Finite F]

theorem binary_price {I T : Type*} [Fintype T] (f : F → I) (Y : Cells F)
    (read : F → (T → Bool) → I) (code : F → T → Bool)
    (correct : ∀ x y, y ∈ Y.atPoint x → read x (code y) = f y) :
    entropy P Set.univ (label f) Y ≤ Fintype.card T := by
  have ls : Lists (label f) Y (2^Fintype.card T) := by
    intro x
    let B (b : T → Bool) := {z | f z = read x b}
    refine ⟨univ.image B,card_image_le.trans (by simp),?_⟩
    intro y hy
    refine mem_image.mpr ⟨code y,mem_univ _,?_⟩
    unfold B
    rw [correct x y hy]
    rfl
  have p := ls.price P (by positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul,bits,one_div,Real.log_inv,neg_neg,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _ log_two_pos.ne'] at p
  exact p

variable {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] [Finite H]
variable (Q : Measure H) [IsProbabilityMeasure Q]

theorem independent_labels {I L : Type*} (f : F → I) (g : H → L) :
    Separate (P.prod Q) (label (fun z => g z.2)) (label (fun z => f z.1)) := by
  intro z
  let A := {x | f x = f z.1}
  let B := {y | g y = g z.2}
  change (P.prod Q).real ({w | f w.1 = f z.1} ∩ {w | g w.2 = g z.2}) =
    (P.prod Q).real {w | f w.1 = f z.1} * (P.prod Q).real {w | g w.2 = g z.2}
  have a : {w : F × H | f w.1 = f z.1} = A ×ˢ Set.univ := by ext; simp [A]
  have b : {w : F × H | g w.2 = g z.2} = Set.univ ×ˢ B := by ext; simp [B]
  have ab : (A ×ˢ (Set.univ : Set H)) ∩ ((Set.univ : Set F) ×ˢ B) = A ×ˢ B :=
    by ext; simp
  rw [a,b,ab,measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
    probReal_univ,probReal_univ,mul_one,one_mul]

theorem fst_price {I : Type*} (f : F → I) :
    price (P.prod Q) (fun z => f z.1) = price P f := by
  have h := read_entropy measurable_fst (P.prod Q) (label f) (blank F)
  rw [(Grid.fst_law Q P).map_eq] at h
  exact h

theorem snd_price {I : Type*} (g : H → I) :
    price (P.prod Q) (fun z => g z.2) = price Q g := by
  have h := read_entropy measurable_snd (P.prod Q) (label g) (blank H)
  have snd : MeasurePreserving Prod.snd (P.prod Q) Q := ⟨measurable_snd,Measure.snd_prod⟩
  rw [snd.map_eq] at h
  exact h

end CutOverlaps.Dictionary.Packet
