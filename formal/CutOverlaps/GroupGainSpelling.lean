import CutOverlaps.GroupGainBatch
import CutOverlaps.WordScreen

/-! The shape of the word experiment. The hidden letters form the B
block, and the label is the array of outer blocks A and R and the
choice between the two middle words. The first group is outermost. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.GroupGain

variable {U : Type*} {b l n : ℕ}

abbrev Mark (U : Type*) (b : ℕ) := (Word U b × Word U b) × Bool
abbrev Groups (U : Type*) (b n : ℕ) := Draw (Word U b × Word U b) (Word U b) n

def width (b l : ℕ) := b + (l + (b + b))

def span (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => d + span d k

theorem span_eq (d n : ℕ) : span d n = n*d := by
  induction n with
  | zero => simp [span]
  | succ n ih => rw [span,ih,Nat.succ_mul,Nat.add_comm]

def single (W : Bool → Word U l) (s : Mark U b) (x : Word U b) : Word U (width b l) :=
  Fin.append s.1.1 (Fin.append (W s.2) (Fin.append x s.1.2))

def tail (w : Groups U b (n+1)) : Groups U b n := (Fin.tail w.1,Fin.tail w.2)

def spell (W : Bool → Word U l) : (n : ℕ) → Groups U b n → Word U (span (width b l) n)
  | 0, _ => Fin.elim0
  | n+1, w => Fin.append (single W (w.1 0) (w.2 0)) (spell W n (tail w))

theorem spell_succ (W : Bool → Word U l) (w : Groups U b (n+1)) :
    spell W (n+1) w = Fin.append (single W (w.1 0) (w.2 0)) (spell W n (tail w)) := rfl

end CutOverlaps.GroupGain
