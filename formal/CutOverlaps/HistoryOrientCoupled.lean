import CutOverlaps.HistoryOrientScale

/-! Compare a finite dyadic reading with the stationary law on the
joint space carrying the same random stopped prefix. -/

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

variable {E : Type} [MeasurableSpace E] {σ : Measure E} [IsProbabilityMeasure σ]
    {ρ : Measure K} {f : X → ℂ} {π : E → X} {q' : E → K}

theorem level_pull (d : Disks.Ground F K D I V i r) (mp : MeasurePreserving π σ μ)
    (q₀ : E → K) (me : Measurable q₀) (eq : ∀ x, (q₀ x : ℂ) = f (π x)) (v : ℕ) :
    level μ f v = Tail.H σ ((Split.bins K v).read me) := by
  have e : (Split.bins K v).read me =
      (Dictionary.label (fun i => planeBin v (f i))).read mp.measurable := by
    refine Cells.ext fun x => Set.ext fun y => ?_
    change q₀ y ∈ (Split.bins K v).atPoint (q₀ x) ↔
      planeBin v (f (π y)) = planeBin v (f (π x))
    rw [Split.bins_eq d.base.core.compact]
    simp only [Lens.square,eq,planeBin,GateGrowth.bin_digit]
  rw [e,Tail.pull mp]
  rfl

theorem paired (d : Disks.Ground F K D I V i r) (left : MeasurePreserving π σ μ)
    (right : MeasurePreserving q' σ ρ) (P : List A) (live : ∀ x, f x ∈ K)
    (ge : 2 ≤ J) (wide : margin d ≤ J)
    (near : ∀ x, dist (f (π x)) (q' x : ℂ) ≤ period (u+J)) :
    level μ (W P ∘ f) (⌈Split.loss φ I P⌉₊+u) ≤ Split.level ρ (u+2) + Split.price d ∧
    Split.level ρ (u+J-margin d) ≤
      level μ (W P ∘ f) (⌈Split.loss φ I P⌉₊+u+J) + Split.price d := by
  let g := fun x => (⟨W P (f x),maps d P (live x)⟩ : K)
  have me := (measurable_of_finite g).comp left.measurable
  have e (v : ℕ) := level_pull d left (g ∘ π) me
    (f := W P ∘ f) (fun x => rfl) v
  rw [e,e,Split.level,←Tail.pull right]
  constructor
  · refine (Tail.expense _ _).trans (add_le_add le_rfl (Split.wide_bill d me ?_))
    intro x y same
    have close := Split.bin_dist d.base.core.compact (x := q' x) (y := q' y)
      (n := u+2) same
    have a := Jet.anti (show u+2 ≤ u+J by omega)
    exact close_forward d P (live _) (live _)
      ((four_points ((near x).trans a) ((near y).trans a) close).trans_eq (quarter u))
  refine Split.wide_charge d right ?_
  intro x y same
  let v := u+J-margin d
  have hv : v+margin d = u+J := Nat.sub_add_cancel (by omega)
  have close := Split.bin_dist d.base.core.compact (x := g (π x)) (y := g (π y))
    (n := ⌈Split.loss φ I P⌉₊+u+J) same
  have fxy : dist (f (π x)) (f (π y)) ≤ period v := by
    apply close_backward d P (live _) (live _)
    rw [Nat.add_assoc _ v, hv,← Nat.add_assoc]
    exact close
  have mm : 0 < margin d := Nat.succ_pos _
  have edge (x : E) : dist (q' x : ℂ) (f (π x)) ≤ period (v+1) :=
    (dist_comm _ _).le.trans ((near x).trans (Jet.anti (by omega)))
  have e₁ : 2*period (v+1) = period v := by
    rw [DistinctPressure.PacketGain.Clock.split_period]
    have : period 1 = 1/2 := by rw [period,tolerance_nat];norm_num
    rw [this]
    ring
  rw [←e₁] at fxy
  refine (four_points (edge x) (edge y) fxy).trans ?_
  have big := (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) d.one).trans (Split.wide d).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right big (period_pos v).le)
  linarith only [e₁]

end CutOverlaps.History.Oriented
