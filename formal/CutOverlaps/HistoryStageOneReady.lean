import CutOverlaps.HistoryStageSeparated

/-! A single marker family and one report precision for every
admissible outer clock and target law in the separated branch. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

variable {i : σ} {k : ℕ → ℕ} {δ : ℝ}

def OneTests (G : Generators σ) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (a : Piece G) (B : Fin s → Piece G) [NeZero s] (n H F : ℕ) (δ : ℝ) : Prop :=
  ∀ {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (A : Z → Piece G),
    count Z ≤ δ/4*n → (∀ z, (A z).length ≤ H*n) →
    ∀ {K : Set unitInterval} (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
      (law : G.family.system.Target n w) (hn : 0 < n),
      let q := (onePacket ν a B A).draw analytic h law hn
      let r := original ν a B A analytic h law hn
      (∀ u, n ≤ (r.piece u).length ∧ (r.piece u).length ≤ (H+4)*n) ∧
      count q.A ≤ (δ + letterCost G)*n ∧
      ∀ {l : ℕ} {V : Type} (P : Word q.A l → V),
        Clock.report q P (F*l*n) → Clock.FromRight q id P (δ*l*n)

theorem separated_selection (G : Generators σ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (moves : ¬ ∃ x ∈ seg, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (i : σ)
    (growth : ∃ p : ℕ, ∀ᶠ m in atTop, m ≤ p*k m)
    (short : ∀ᶠ m in atTop, k m ≤ m) (sep : Separated G E) (pos : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, ∀ [NeZero s],
      ∀ᶠ ℓ : ℕ in atTop, ∃ B : Fin s → Scale.Support G.family.system (ℓ+1),
        Function.Injective B ∧ ∀ H : ℕ, ∃ F : ℕ, ∀ᶠ n : ℕ in atTop,
          OneTests G analytic (anchor G i (k n)) (fun j => ⟨ℓ+1,B j⟩) n H F δ := by
  have quarter : 0 < δ/4 := by positivity
  filter_upwards [many quarter (letterCost G)] with s pay
  intro inst
  filter_upwards [markers G analytic moves np i growth s 2 (E*2)] with ℓ ready
  obtain ⟨B,inj,ok⟩ := ready
  refine ⟨B,inj,?_⟩
  intro H
  obtain ⟨F,test⟩ := ok (H+4)
  refine ⟨F,?_⟩
  filter_upwards [test,short,padded analytic sep 2,negligible quarter (count (Fin s)),
    stamp_small quarter,eventually_ge_atTop (ℓ+1)] with n tests sm clear cost fee big
  obtain ⟨o⟩ := tests
  intro Z _ _ _ _ ν _ A cheap len K h w law hn
  let a := anchor G i (k n)
  let b := fun j => (⟨ℓ+1,B j⟩ : Piece G)
  have size : n+a.length ≤ 2*n := by change n+k n ≤ _; omega
  have cap (z : Z) (j : Fin s) :
      (A z).length + a.length + (b j).length + n + a.length ≤ (H+4)*n := by
    change (A z).length + k n + (ℓ+1) + n + k n ≤ _
    rw [Nat.add_mul]
    specialize len z
    omega
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [one_length]
    exact ⟨(Nat.le_add_left _ _).trans (Nat.le_add_right _ _),cap _ _⟩
  · refine (one_count ν a b A analytic h law hn).trans ?_
    linarith only [cost,cheap,mul_nonneg pos.le (Nat.cast_nonneg n)]
  intro l V P rep
  refine one_right ν a b A analytic h law hn o (clear a size) size cap P rep ?_
  rw [mul_div_right_comm]
  linarith only [cost,cheap,fee,mul_le_mul_of_nonneg_right pay.2 (Nat.cast_nonneg n)]

end CutOverlaps.History.Cylinder
