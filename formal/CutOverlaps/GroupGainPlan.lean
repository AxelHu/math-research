import CutOverlaps.GroupGainFront
import CutOverlaps.GroupGainSpelling

/-! Each group uses four stationary blocks, including the entire
middle word as one block. The last cut is at the end of the word
and resamples only the empty suffix. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.GroupGain
open Angles

def plan (b l : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 0
  | n+1 => front b (front l (front b (front b (plan b l n))))

theorem fits_plan (b l n : ℕ) : fits (plan b l n) (4*n) (span (width b l) n) := by
  induction n with
  | zero => exact ⟨monotone_const,fun i hi => by omega⟩
  | succ n ih =>
    rw [plan,span,width,Nat.mul_succ]
    simp only [Nat.add_assoc]
    exact ((((ih.front b).front b).front l).front b)

variable {U : Type*} [MeasurableSpace U] (p : Process U) {b l n : ℕ}

private theorem weight_cast {m t : ℕ} {u : Word U m} {v : Word U t} (pos : ℕ → ℕ)
    (k : ℕ) (h : m = t) (eq : u = v ∘ Fin.cast h) :
    pieces p m pos k {u} = pieces p t pos k {v} := by
  subst t
  simpa using congrArg (fun a => pieces p m pos k {a}) eq

theorem rotate {a c d : ℕ} (pos : ℕ → ℕ) (k : ℕ)
    (u : Word U a) (v : Word U c) (w : Word U d) :
    pieces p ((a+c)+d) pos k {Fin.append (Fin.append u v) w} =
      pieces p (a+(c+d)) pos k {Fin.append u (Fin.append v w)} :=
  weight_cast p pos k (Nat.add_assoc a c d) (Fin.append_assoc u v w)

theorem pieces_congr {k : ℕ} {pos pos' : ℕ → ℕ} (eq : ∀ i < k, pos i = pos' i) (m : ℕ) :
    pieces p m pos k = pieces p m pos' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pieces,pieces,ih (fun i hi => eq i (by omega)),eq k (Nat.lt_succ_self k)]

def cuts (b l n : ℕ) (i : Fin (4*n)) := plan b l n i.val

theorem word_pieces (b l n m : ℕ) :
    onWords p m (cuts b l n) = pieces p m (plan b l n) (4*n) := by
  apply pieces_congr
  intro i hi
  simp only [endAt,dif_pos hi,cuts]

variable [MeasurableSingletonClass U] [Nonempty U]

theorem group_weight (W : Bool → Word U l) (w : Groups U b (n+1)) :
    onWords p _ (cuts b l (n+1)) {spell W (n+1) w} =
      marginal p b {(w.1 0).1.1} * (marginal p l {W (w.1 0).2} *
      (marginal p b {w.2 0} * (marginal p b {(w.1 0).1.2} *
      onWords p _ (cuts b l n) {spell W n (tail w)}))) := by
  have h := fits_plan b l n
  have hb := (h.front b).front b
  rw [← Nat.add_assoc b b] at hb
  have hl := hb.front l
  rw [← Nat.add_assoc l (b + b)] at hl
  rw [word_pieces,word_pieces,plan,spell_succ,single]
  change pieces p ((b+(l+(b+b))) + span (width b l) n) _ (4*n+4) {_} = _
  erw [rotate,front_append p hl,rotate,
    front_append p hb,rotate,front_append p (h.front b),front_append p h]

end CutOverlaps.GroupGain
