import CutOverlaps.PacketGainReuseDimensions
import CutOverlaps.IidSpelling

/-! An ordered, disjoint slot certificate. The number of original
letters in a slot is fixed. Letters outside the slots need only
have been prescribed after fixing a template. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

structure SlotLaw (G : Generators σ) where
  A : Type
  [space : MeasurableSpace A]
  [atoms : MeasurableSingletonClass A]
  [finite : Fintype A]
  [live : Nonempty A]
  ν : Measure A
  [prob : IsProbabilityMeasure ν]
  length : ℕ
  positive : 0 < length
  spell : A → Scale.Support G.family.system length

attribute [instance] SlotLaw.space SlotLaw.atoms SlotLaw.finite SlotLaw.live SlotLaw.prob

namespace SlotLaw

variable (S : SlotLaw G)

def letter (a : S.A) : Piece G := ⟨S.length,S.spell a⟩

inductive Placed : ∀ {r : ℕ}, (Word S.A r → Piece G) → Prop where
  | closed (p : Piece G) : Placed (fun _ : Word S.A 0 => p)
  | free : Placed (fun v : Word S.A 1 => S.letter (v 0))
  | join {k l m : ℕ} {f : Word S.A k → Piece G} {g : Word S.A l → Piece G}
      (count : k+l=m) (left : Placed f) (right : Placed g) :
      Placed (fun w : Word S.A m =>
        (f (fun i => w (Fin.cast count (Fin.castAdd l i)))).join
          (g (fun i => w (Fin.cast count (Fin.natAdd k i)))))

variable {S} {f : Word S.A n → Piece G}

theorem Placed.before (ok : S.Placed f) (p : Piece G) :
    S.Placed (fun w => p.join (f w)) := by
  have both := Placed.join (Nat.zero_add n) (Placed.closed p) ok
  have reading (i : Fin n) : Fin.cast (Nat.zero_add n) (Fin.natAdd 0 i) = i := by
    ext
    simp
  simpa only [reading] using both

theorem Placed.after (ok : S.Placed f) (p : Piece G) :
    S.Placed (fun w => (f w).join p) := by
  have both := Placed.join (Nat.add_zero n) ok (Placed.closed p)
  have reading (i : Fin n) : Fin.cast (Nat.add_zero n) (Fin.castAdd 0 i) = i := by
    ext
    rfl
  simpa only [reading] using both

theorem Placed.length (ok : S.Placed f) (v w : Word S.A n) :
    (f v).length = (f w).length ∧ n*S.length ≤ (f v).length := by
  induction ok with
  | closed p => simp
  | free => simp [letter]
  | @join k l m f g count _ _ left right =>
    let x (z : Word S.A m) := fun i => z (Fin.cast count (Fin.castAdd l i))
    let y (z : Word S.A m) := fun i => z (Fin.cast count (Fin.natAdd k i))
    change (f (x v)).length + (g (y v)).length =
        (f (x w)).length + (g (y w)).length ∧ m*S.length ≤
          (f (x v)).length + (g (y v)).length
    obtain ⟨f_eq,f_bound⟩ := left (x v) (x w)
    obtain ⟨g_eq,g_bound⟩ := right (y v) (y w)
    exact ⟨congrArg₂ Nat.add f_eq g_eq,
      (congrArg (· * S.length) count.symm).le.trans
        ((Nat.add_mul _ _ _).le.trans (Nat.add_le_add f_bound g_bound))⟩

end SlotLaw
end DistinctPressure.PacketGain
