import CutOverlaps.HistoryStageThree

/-! Marker choice for the reused-word branch. The length and
entropy budgets for the separated alphabet may depend on the
old law but are fixed before choosing any marker. -/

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

variable {k : ℕ → ℕ} {δ : ℝ} {o : Source K}

def ThreeTests (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (a : Piece G) (B : Fin s → Piece G) [NeZero s]
    (n c b J H F : ℕ) (C δ : ℝ) : Prop :=
  ∀ {Z X : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] [Fintype X] [Nonempty X]
    (ν : Measure Z) [IsProbabilityMeasure ν] (A L M : Z → Piece G) (p : Z → X),
    count X ≤ δ/4*n → count Z ≤ C*n →
    n+a.length ≤ b*n → (∀ z, ((M z).join a).length ≤ b*n) → DisjointClass M p →
    ∀ {m : ℕ}, m ≤ J*n → (∀ v : Word o.A m, ((r.row v).join a).length ≤ b*n) →
    ∀ (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
      (law : G.family.system.Target n w) (hn : 0 < n) (hm : 0 < m),
      let S := three ν a B A L M
      let q := S.draw r analytic h law hn hm
      let u := S.target r analytic h law hn hm
      let v := S.copies r analytic h law hn hm
      let y := S.extras r analytic h law hn hm
      let orig := S.original r analytic h law hn hm
      (∀ u, (orig.piece u).length ≤ H*n) →
      ∀ {l : ℕ} {V : Type} (P : Word q.A l → V),
        Clock.report q P (F*l*n) →
        Clock.FromRight q (threeLabel G analytic o q a.value u v y c) P (δ*l*n)

theorem reuse_selection (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (moves : ¬ ∃ x ∈ seg, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (i : σ)
    (growth : ∃ p : ℕ, ∀ᶠ m in atTop, m ≤ p*k m)
    (pos : 0 < δ) (C : ℝ) (J : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ [NeZero s], ∀ c b : ℕ,
      ∀ᶠ ℓ : ℕ in atTop, ∃ B : Fin s → Scale.Support G.family.system (ℓ+1),
        Function.Injective B ∧ ∀ H : ℕ, ∃ F : ℕ, ∀ᶠ n : ℕ in atTop,
          ThreeTests r analytic (anchor G i (k n)) (fun j => ⟨ℓ+1,B j⟩) n c b J H F C δ := by
  have quarter : 0 < δ/4 := by positivity
  filter_upwards [many quarter (letterCost G + C + count o.A*J)] with s pay
  intro inst c b
  obtain ⟨D,full⟩ := disjoint_scale G b
  let E := max D (max (c+G.family.system.letters.card) (c+Fintype.card o.A*J))
  have lo : c+G.family.system.letters.card ≤ E :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hi : c+Fintype.card o.A*J ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [markers G analytic moves np i growth s b E] with ℓ ready
  obtain ⟨B,inj,ok⟩ := ready
  refine ⟨B,inj,?_⟩
  intro H
  obtain ⟨F,test⟩ := ok H
  refine ⟨F,?_⟩
  filter_upwards [test,full E (le_max_left _ _),negligible quarter (count (Tickets s)),
    stamp_small (show 0 < δ/12 by positivity)] with n trials stable fixed tags
  obtain ⟨trial⟩ := trials
  intro Z X _ _ _ _ _ _ ν _ A L M p small large size middle dis m cnt old h w law hn hm
    S q u v y orig short l V P report
  refine three_right r ν _ _ A L M analytic h law hn hm p trial lo (old_room hi cnt)
    size middle old (stable _ M p middle dis) short ?_ P report
  have limit : (letterCost G*n + count Z + count o.A*m) / s ≤ δ/4*n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right pay.2 (Nat.cast_nonneg n))
    rw [div_mul_eq_mul_div]
    have past := mul_le_mul_of_nonneg_left
      (show (m:ℝ) ≤ J*(n:ℝ) by exact_mod_cast cnt) (count_positive o.A)
    exact div_le_div_of_nonneg_right (by linarith only [large,past]) (Nat.cast_nonneg _)
  linarith only [fixed,small,limit,tags]

end CutOverlaps.History.Cylinder
