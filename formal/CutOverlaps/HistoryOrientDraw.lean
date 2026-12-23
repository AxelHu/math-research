import CutOverlaps.HistoryOrientSmall

/-! The bridge choices and both visible families are retained.
The independent middle draws remain hidden in the common label. -/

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

abbrev Index (M J : ℕ) := Fin M → Bool × Fin J × Bool
abbrev Ends (M : ℕ) := Fin M → s.X × s.X
abbrev Middle (M : ℕ) := Fin M → s.X
abbrev Records (M J : ℕ) := Index M J × Ends s M × Middle s M

abbrev indexLaw (M J : ℕ) := copies (selector J) M
abbrev endsLaw (M : ℕ) := copies (s.ν.prod s.ν) M
abbrev middleLaw (M : ℕ) := copies s.ν M
abbrev law (M J : ℕ) := (indexLaw M J).prod ((endsLaw s M).prod (middleLaw s M))
abbrev idx (M J : ℕ) : Records s M J → Index M J := Prod.fst

def grouped (M J : ℕ) : Records s M J ≃ Record s.X s.X s.X J M where
  toFun x := (fun i => (((x.2.1 i,(x.1 i).2.1),(x.1 i).2.2),(x.1 i).1),x.2.2)
  invFun w := (fun i => ((w.1 i).2,(w.1 i).1.1.2,(w.1 i).1.2),
    fun i => (w.1 i).1.1.1,w.2)
  left_inv _ := rfl
  right_inv _ := rfl

def seen (M J : ℕ) : Cells (Records s M J) :=
  Dictionary.label (fun x => (grouped s M J x).1)

variable (bridge : Bool × Fin J × Bool → List A)

def triple (x : Bool × Fin J × Bool) (z : s.X × s.X) (u : s.X) :=
  s.word z.1 ++ (bridge x ++ (s.word u ++ s.word z.2))

def word : (M : ℕ) → Records s M J → List A
  | 0, _ => []
  | M+1, x => triple s bridge (x.1 0) (x.2.1 0) (x.2.2 0) ++
      word M (Fin.tail x.1,Fin.tail x.2.1,Fin.tail x.2.2)

def tail (x : Records s (M+1) J) : Records s M J :=
  (Fin.tail x.1,Fin.tail x.2.1,Fin.tail x.2.2)

omit [Fintype A] in
theorem word_step (x : Records s (M+1) J) :
    word s bridge (M+1) x =
      triple s bridge (x.1 0) (x.2.1 0) (x.2.2 0) ++ word s bridge M (tail s x) := rfl

omit [Fintype A] in
theorem specialize (L : Bool → List A) (T : ℕ → Bool → List A)
    (M : ℕ) (x : Records s M J) :
    word s (link L T) M x =
      composite s.word s.word s.word L T M (grouped s M J x) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [word_step,composite_step,ih]
    simp only [triple,segment,front,link,grouped,Equiv.coe_fn_mk,List.append_assoc]
    rfl

end ShortGate

end CutOverlaps.History.Oriented
