import CutOverlaps.HistoryOrientMacro

/-! A common choice of bridge words and group count for both gates.
The lower bound on N/b is independent of the later choices of
separated alphabet, width, shift range, and exterior allowance. -/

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

open MobiusOverlaps.Cuts (Word)
open Macro (seam depth width)

variable {H : ℕ}

structure Gates (d : Disks.Ground F K D I V i r) (δ η : ℝ)
    (L : Bool → List A) (T : ℕ → Bool → List A) (M H : ℕ) : Prop where
  positive : 0 < M
  start : 1 ≤ H
  small : ∀ {a : ℝ} (p : Split.Sep d a), δ < a → ∀ l : ℕ, 0 < l →
    ∀ᶠ J in atTop, ∀ [NeZero J], ∃ c : ℕ, ∀ᶠ n in atTop,
      Small d n (6*M*l) (l*n) J δ a η c
        (ShortGate.law (p.restart n (2*l)) M J)
        (ShortGate.word (p.restart n (2*l)) (link L T) M)
        (ShortGate.idx (p.restart n (2*l)) M J)
        (ShortGate.seen (p.restart n (2*l)) M J)
  large : ∀ c : ℕ, ∀ᶠ b : ℕ in atTop, ∀ J : ℕ, 0 < J →
    ∀ᶠ n : ℕ in atTop, ∀ q : Pack A, Cut q L T J →
      Good d J δ (b*n) (c*n) (c*n) q.ν q.word →
      q.Macro φ I K D (b*n) H (10*M) (20*M) η

theorem gates (d : Disks.Ground F K D I V i r) (pos : 0 < δ) (tol : 0 < η) :
    ∃ L T M H, Gates d δ η L T M H := by
  obtain ⟨L,T,ε,pe,M,pm,gain⟩ := gains d pos tol
  obtain ⟨H,ph⟩ := exists_nat_gt (4*δ/ε)
  have ph' : 1 ≤ H := (Nat.cast_pos (α := ℝ)).mp ((by positivity : 0 < 4*δ/ε).trans ph)
  refine ⟨L,T,M,H,pm,ph',?_,?_⟩
  · intro a p less l pl
    filter_upwards [width p pos less] with J ready
    intro _
    obtain ⟨c,ok⟩ := ShortGate.supply p L T l M ready
    obtain ⟨n₀,late⟩ := eventually_atTop.1 (gain J (NeZero.pos _))
    refine ⟨c,?_⟩
    filter_upwards [eventually_ge_atTop (J+Split.reach d),eventually_ge_atTop n₀]
      with n enough big
    have step := Nat.le_mul_of_pos_left n pl
    exact ok n (enough.trans step) pe.le (late _ (big.trans step))
  intro c
  obtain ⟨k,pk⟩ := exists_nat_gt (12*c*δ/ε)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop c,eventually_ge_atTop k]
    with b pb cb kb
  intro J pj
  letI : NeZero J := ⟨pj.ne'⟩
  obtain ⟨n₀,late⟩ := eventually_atTop.1 (gain J pj)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop n₀] with n pn big
  intro q s h
  have rate := (div_lt_iff₀' pe).mp (pk.trans_le (Nat.cast_le.mpr kb))
  have start := (div_lt_iff₀' pe).mp ph
  refine s.supply pos.le pe.le h (Nat.mul_pos pb pn) (Nat.mul_le_mul_right n cb)
    ?_ start.le ph' pm (fun N high => late N ?_)
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right rate.le (Nat.cast_nonneg n)]
  exact big.trans ((Nat.le_mul_of_pos_left n pb).trans
    ((Nat.le_mul_of_pos_left _ ph').trans high))

end CutOverlaps.History.Oriented
