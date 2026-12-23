import CutOverlaps.HistoryOrientPeel

/-! The leakage and end costs are uniform in the original block length. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

namespace ShortGate

variable (s : Split.Draw A) {β α : ℝ}

variable (bridge : Bool × Fin J × Bool → List A)

theorem fixed_batch (h : Split.Batch d n k a C s.ν s.word)
    (size : ∀ x, Split.fee d (bridge x) ≤ B) (M : ℕ) (x : Index M J) :
    Split.Batch d n (M*(3*k)) a (M*(3*C+B+Split.tax d)+Split.tax d)
      ((endsLaw s M).prod (middleLaw s M)) (fun z => word s bridge M (x,z)) := by
  induction M with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul,zero_add]
    refine ⟨Split.Tape.aux _ _ (fun _ => ?_),fun _ => ?_,fun _ => ?_⟩ <;>
      simp only [word,empty,Split.empty d,Nat.cast_zero,zero_mul,zero_add,le_refl]
  | succ M ih =>
    have g := (triple_batch s bridge h size (x 0)).concat (ih (Fin.tail x))
    rw [Nat.succ_mul,Nat.add_comm (M * (3*k)),Nat.cast_succ,add_mul,one_mul,
      add_comm ((M:ℝ) * _),add_assoc]
    exact g.reindex (peel s M) (peel_weight s M) (fun _ => rfl)

theorem batch [NeZero J] (h : Split.Batch d n k a C s.ν s.word)
    (size : ∀ x, Split.fee d (bridge x) ≤ B) (M : ℕ) :
    Split.Batch d n (M*(3*k)) a (Split.tax d+(M*(3*C+B+Split.tax d)+Split.tax d))
      (law s M J) (word s bridge M) :=
  Split.Batch.mix (fixed_batch s bridge h size M)

def fee (d : Disks.Ground F K D I V i r) := ⌈Split.tax d⌉₊

theorem empty_fee : Split.fee d [] ≤ (fee d:ℝ) := by
  rw [empty]
  exact Nat.le_ceil _

theorem block (pos : 0 ≤ δ) (h : Good d J δ n c j s.ν s.word)
    (size : ∀ x, Split.fee d (bridge x) ≤ b) (x : Bool × Fin J × Bool) :
    Good d J δ (3*n) (3*c+b+fee d) (3*j+2*c+b)
      ((s.ν.prod s.ν).prod s.ν) (fun z => triple s bridge x z.1 z.2) := by
  have w := (h.concat pos h).surround pos (bridge x) [] (size x) empty_fee
  have g := h.concat pos w
  rw [show n+(n+n)=3*n by omega,show c+(b+(c+c)+fee d)=3*c+b+fee d by omega,
    show j+c+(b+(j+c+j))=3*j+2*c+b by omega] at g
  refine g.reindex (rotate s) (rotate_weight s) ?_
  rintro ⟨⟨i,j⟩,u⟩
  simp only [rotate,Equiv.coe_fn_mk,triple,List.append_nil]

end ShortGate

end CutOverlaps.History.Oriented
