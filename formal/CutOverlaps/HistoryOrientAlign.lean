import CutOverlaps.HistoryOrientRows

/-! In a row of Macro.width p+1+p+p the chosen packet is cut immediately
before and after its bridge. The last p packets furnish the tail. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable  {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {U : X → List A} {U' : Y → List A}

open MobiusOverlaps.Cuts (Word)
open Macro (seam letter head paired head_weight depth width)

namespace Cut
variable (s : Cut q L T J) (p : ℕ)

abbrev Outer (p : ℕ) := Word q.R p × s.X
abbrev Inner (p : ℕ) := s.Z × Word q.R p

abbrev outerLaw (p : ℕ) := (q.roll p).prod s.μ
abbrev innerLaw (p : ℕ) := s.ν.prod (q.roll p)

def outer (p : ℕ) (x : s.Outer p) := q.row x.1 ++ s.first x.2
def inner (p : ℕ) (v : s.Inner p) := s.last v.1 ++ q.row v.2

abbrev View (p : ℕ) := Env (s.Outer p) (Word q.R p) J
abbrev viewLaw (p : ℕ) := (Shift.env (s.outerLaw p) (q.roll p) J).prod coin

def align : (s.View p × Bool) × s.Inner p ≃
    Word q.R p × q.R × Word q.R p × Word q.R p where
  toFun u := (u.1.1.1.1.1.1,
    s.put ((u.1.1.1.1.1.2,u.1.2,u.1.1.1.2,u.1.1.2),u.2.1),u.2.2,u.1.1.1.1.2)
  invFun v :=
    let e := s.put.symm v.2.1
    ((((((v.1,e.1.1),v.2.2.2),e.1.2.2.1),e.1.2.2.2),e.1.2.1),e.2,v.2.2.1)
  left_inv u := by simp only [Equiv.symm_apply_apply]
  right_inv v := by
    change (v.1,s.put (s.put.symm v.2.1),v.2.2) = v
    rw [Equiv.apply_symm_apply]

theorem align_mass (u : (s.View p × Bool) × s.Inner p) :
    (((s.viewLaw p).prod coin).prod (s.innerLaw p)).real {u} =
    ((q.roll p).prod (q.ν.prod ((q.roll p).prod (q.roll p)))).real {s.align p u} := by
  obtain ⟨⟨⟨⟨⟨⟨v,x⟩,w⟩,j⟩,b⟩,a⟩,z,r⟩ := u
  simp only [align,Equiv.coe_fn_mk,viewLaw,outerLaw,innerLaw,Shift.env,Split.prod_weight,
    s.weight,selector]
  ring

theorem align_word (u : (s.View p × Bool) × s.Inner p) :
    segment (s.outer p) (fun w : Word q.R p => q.row w) (s.inner p) L T u.1 u.2 =
      q.row (s.align p u).1 ++ (q.word (s.align p u).2.1 ++
        (q.row (s.align p u).2.2.1 ++ q.row (s.align p u).2.2.2)) := by
  obtain ⟨⟨⟨⟨⟨⟨v,x⟩,w⟩,j⟩,b⟩,a⟩,z,r⟩ := u
  simp only [align,Equiv.coe_fn_mk,segment,front,s.shape,link,outer,inner,List.append_assoc]

def one [NeZero J] : Packing q (Macro.width p)
    (((s.viewLaw p).prod coin).prod (s.innerLaw p))
    (fun u => segment (s.outer p) (fun w : Word q.R p => q.row w) (s.inner p) L T u.1 u.2) :=
  ((Packing.row q p).join ((Packing.packet q).join
    ((Packing.row q p).join (Packing.row q p)))).reindex (s.align p) (s.align_mass p) (s.align_word p)

def all [NeZero J] (M : ℕ) : Packing q (M*Macro.width p)
    (law (s.outerLaw p) (q.roll p) (s.innerLaw p) J M)
    (composite (s.outer p) (fun w : Word q.R p => q.row w) (s.inner p) L T M) :=
  Packing.many _ _ _ _ _ (s.one p) M

end Cut

end CutOverlaps.History.Oriented
