import ChainDynamics.Step
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Order.Sublattice

/-! An ordinal sum of diamonds in every rank d, realized as a width-two
strip in the product of two chains. Odd ranks have a final top edge. -/

noncomputable section

namespace LinearRate.Strip

open AnalyticSpectrum.Uncross MeasureTheory

def inStrip (d : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 ≤ d/2 ∧ x.2 ≤ (d+1)/2 ∧ x.1 ≤ x.2 + 1 ∧ x.2 ≤ x.1 + 1

def carrier (d : ℕ) : Sublattice (ℕ × ℕ) where
  carrier := {x | inStrip d x}
  supClosed' := by
    intro x hx y hy
    change inStrip d x at hx
    change inStrip d y at hy
    change inStrip d (max x.1 y.1, max x.2 y.2)
    dsimp only [inStrip] at hx hy ⊢
    omega
  infClosed' := by
    intro x hx y hy
    change inStrip d x at hx
    change inStrip d y at hy
    change inStrip d (min x.1 y.1, min x.2 y.2)
    dsimp only [inStrip] at hx hy ⊢
    omega

abbrev X (d : ℕ) := ↥(carrier d)

theorem bounds {d : ℕ} (x : X d) : inStrip d x.val := x.property

instance top (d : ℕ) : OrderTop (X d) where
  top := ⟨(d/2, (d+1)/2), by
    change inStrip d (d/2, (d+1)/2)
    dsimp only [inStrip]
    omega⟩
  le_top x := ⟨(bounds x).1, (bounds x).2.1⟩

instance bottom (d : ℕ) : OrderBot (X d) where
  bot := ⟨(0,0), by change inStrip d (0,0); simp [inStrip]⟩
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _⟩

instance finite (d : ℕ) : Finite (X d) := by
  let f : X d → Fin (d/2+1) × Fin ((d+1)/2+1) := fun x : X d => (⟨x.val.1, Nat.lt_succ_of_le (bounds x).1⟩,
    ⟨x.val.2, Nat.lt_succ_of_le (bounds x).2.1⟩)
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (Prod.ext (congrArg (fun u => u.1.val) he) (congrArg (fun u => u.2.val) he))

def dimension (d : ℕ) : Dimension (X d) where
  dim x := x.val.1 + x.val.2
  strict := by
    intro x y
    rw [lt_iff_le_not_ge]
    rintro ⟨hxy, hyx⟩
    change x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2 at hxy
    change ¬(y.val.1 ≤ x.val.1 ∧ y.val.2 ≤ x.val.2) at hyx
    change x.val.1 + x.val.2 < y.val.1 + y.val.2
    omega
  modular := by
    intro x y
    change (min x.val.1 y.val.1 + min x.val.2 y.val.2) +
      (max x.val.1 y.val.1 + max x.val.2 y.val.2) =
      x.val.1 + x.val.2 + (y.val.1 + y.val.2)
    omega

theorem hd (d : ℕ) : Measurable (dimension d).dim := measurable_of_countable _

theorem op (d : ℕ) : Operations (X d) :=
  ⟨measurable_of_countable _, measurable_of_countable _⟩

theorem rank_top (d : ℕ) : (dimension d).dim ⊤ = d := by
  change d/2 + (d+1)/2 = d
  omega

theorem rank_bottom (d : ℕ) : (dimension d).dim ⊥ = 0 := rfl

def a (d : ℕ) (i : Fin (d/2)) : X d :=
  ⟨(i.val, i.val+1), by
    change inStrip d (i.val, i.val+1)
    dsimp only [inStrip]
    omega⟩

def b (d : ℕ) (i : Fin (d/2)) : X d :=
  ⟨(i.val+1, i.val), by
    change inStrip d (i.val+1, i.val)
    dsimp only [inStrip]
    omega⟩

variable (d : ℕ)

theorem a_injective : Function.Injective (a d) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : X d => x.val.1) h)

theorem b_injective : Function.Injective (b d) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : X d => x.val.2) h)

theorem ab (i j : Fin (d/2)) : a d i ≠ b d j := by
  intro h
  have h1 : i.val = j.val+1 := congrArg (fun x : X d => x.val.1) h
  have h2 : i.val+1 = j.val := congrArg (fun x : X d => x.val.2) h
  omega

theorem apart (i : Fin (d/2)) : ¬(a d i ≤ b d i ∨ b d i ≤ a d i) := by
  change ¬(i.val ≤ i.val+1 ∧ i.val+1 ≤ i.val ∨ i.val+1 ≤ i.val ∧ i.val ≤ i.val+1)
  omega

theorem tilted (x y : X d) (h : x.val.1 < y.val.1 ∧ y.val.2 < x.val.2) :
    ∃ i : Fin (d/2), x = a d i ∧ y = b d i := by
  have hx := bounds x
  have hy := bounds y
  unfold inStrip at hx hy
  let i : Fin (d/2) := ⟨x.val.1, by omega⟩
  refine ⟨i, Subtype.ext (Prod.ext rfl ?_), Subtype.ext (Prod.ext ?_ ?_)⟩
  · change x.val.2 = x.val.1+1
    omega
  · change y.val.1 = x.val.1+1
    omega
  change y.val.2 = x.val.1
  omega

theorem cases_cross (z : X d × X d) :
    z ∈ crossings (X d) ↔ ∃ i : Fin (d/2), z = (a d i, b d i) ∨ z = (b d i, a d i) := by
  rcases z with ⟨x,y⟩
  constructor
  · intro h
    change ¬((x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2) ∨
      (y.val.1 ≤ x.val.1 ∧ y.val.2 ≤ x.val.2)) at h
    rcases lt_or_ge x.val.1 y.val.1 with hl | hl
    · obtain ⟨i, rfl, rfl⟩ := tilted d x y ⟨hl, by omega⟩
      exact ⟨i, Or.inl rfl⟩
    obtain ⟨i, rfl, rfl⟩ := tilted d y x ⟨by omega, by omega⟩
    exact ⟨i, Or.inr rfl⟩
  rintro ⟨i, h | h⟩
  · rw [h]
    exact apart d i
  rw [h]
  exact fun he => apart d i he.symm

end LinearRate.Strip
