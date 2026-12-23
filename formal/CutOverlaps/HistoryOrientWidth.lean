import CutOverlaps.HistoryOrientCoupled

/-! At all interior levels the shift window has zero deficit,
even after any fixed prefix and any independent tail. -/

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

variable (p : Split.Sep d a)

structure Width (p : Split.Sep d a) (δ : ℝ) (J : ℕ) : Prop where
  positive : 0 < δ
  rate : 0 ≤ a
  two : 2 ≤ J
  wide : margin d ≤ J
  room : δ*J + 2*(p.bound + Split.price d) +
    p.rate * ((margin d:ℝ)+2) ≤ p.rate * J

theorem width (pos : 0 < δ) (less : δ < a) : ∀ᶠ J in atTop, Width p δ J := by
  have h := sub_pos.mpr (less.trans_le (p.rate_ge (pos.le.trans less.le)))
  obtain ⟨m,wide⟩ := exists_nat_gt ((2*(p.bound + Split.price d) +
    p.rate * ((margin d:ℝ)+2)) / (p.rate - δ))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2,
    eventually_ge_atTop (margin d)] with J big two enough
  refine ⟨pos,pos.le.trans less.le,two,enough,?_⟩
  have e := (div_lt_iff₀ h).mp (wide.trans_le (Nat.cast_le.mpr big))
  linarith only [e]

set_option maxHeartbeats 500000 in
theorem zero_gap (ready : Width p δ J) (ν : Measure Y) [IsProbabilityMeasure ν]
    (z : Y → ℂ) (live : ∀ y, z y ∈ K) (P : List A)
    (le : u + J + Split.reach d ≤ k*n) :
    gap (level ((p.restart n k).ν.prod ν)
      (watch φ P (p.restart n k).word z)) J δ (⌈Split.loss φ I P⌉₊+u) = 0 := by
  let s := p.restart n k
  let f := run φ s.word z
  have first : MeasurePreserving (@Prod.fst s.X Y) (s.ν.prod ν) s.ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have second : MeasurePreserving (@Prod.fst (s.X × Y) K)
      ((s.ν.prod ν).prod p.law) (s.ν.prod ν) := ⟨measurable_fst,Measure.fst_prod⟩
  have aux := (Split.Draw.preserved d.base.core p.law s (p.restart_fixed n k)).comp
    (first.prod (MeasurePreserving.id p.law))
  have hz (x : s.X × Y) : f x ∈ K := maps d (s.word x.1) (live x.2)
  have close (x : (s.X × Y) × K) :
      dist (f x.1) (W (s.word x.1.1) x.2) ≤ period (u+J) := by
    apply Split.span d _ (interior_subset (d.base.sub (live x.1.2)))
      (interior_subset (d.base.sub x.2.property))
    refine (Nat.cast_le.mpr le).trans ?_
    rw [Nat.cast_mul]
    exact (p.restart_cost n k x.1.1).1
  obtain ⟨high,low⟩ := paired d second aux P hz ready.two ready.wide close
  have h := (abs_le.mp (p.level_rate ready.rate (u+2))).2
  have l := (abs_le.mp (p.level_rate ready.rate (u+J-margin d))).1
  rw [Nat.cast_sub (by have := ready.wide;omega)] at l
  push_cast at l h
  apply max_eq_left
  change δ*J - (level (s.ν.prod ν) (W P ∘ f) _ - level (s.ν.prod ν) (W P ∘ f) _) ≤ 0
  linarith only [ready.room,l,h,high,low]

end CutOverlaps.History.Oriented
