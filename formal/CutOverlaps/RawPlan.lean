import CutOverlaps.FixedTargets
import CutOverlaps.Sampling

/-! For any prescribed positive word law the process supplies a
single set and a rate for all subsequent lengths. The guard count
may be arbitrarily large after the slot size is fixed. -/

noncomputable section
open MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {ℓ : ℕ} {η r : ℝ} {n K : ℕ}

structure Draw (p : Process A) (q : Word A ℓ → ℝ) (r η : ℝ) (n K : ℕ) where
  long : 0 < n
  guard : 8 ≤ K
  ρ : ℝ
  positive : 0 < ρ
  strong : rateEnough (Fintype.card A) (rawLength ℓ n) K ρ
  G : Set (Path A)
  measurable : MeasurableSet G
  small : p.law.real Gᶜ ≤ Real.sqrt η
  tests : AllTests p.law (shift (rawLength ℓ n)) (chosen ℓ n) (surroundings ℓ n) G q r ρ

omit [Nonempty A] in
theorem draw (p : Process A) (hp : p.Positive)
    {q : Word A ℓ → ℝ} (pos : ∀ x, 0 < q x) (qs : ∑ x, q x = 1)
    (nr : 0 ≤ r) (sr : r < 1) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop, Nonempty (Draw p q r η n K) := by
  classical
  obtain ⟨ρ,hρ,event⟩ := for_raw p hp ℓ pos qs (Real.sqrt_pos.mpr hη) nr sr
  filter_upwards [event,eventually_ge_atTop 1] with n hn long
  obtain ⟨G,hG,small,tests⟩ := hn
  obtain ⟨k,lo,large⟩ := choose_guard (Fintype.card A) (rawLength ℓ n) hρ
  filter_upwards [eventually_ge_atTop k] with K hk
  exact ⟨⟨long,lo.trans hk,ρ,hρ,le_trans large
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hρ.le),G,hG,small.le,tests⟩⟩

structure Scales (K : ℕ) where
  c : ℕ
  scale : K+1 ≤ c
  C : ℝ
  cost : 0 ≤ C
  profile : ℕ → ℝ
  decreasing : Antitone profile
  nonneg : ∀ j, 0 ≤ profile j
  decay : Tendsto profile atTop (𝓝 0)
  err : ℕ → ℝ
  negligible : Tendsto err atTop (𝓝 0)

variable {p : Process A} {q : Word A ℓ → ℝ} {ι : Type*}
    {ν : ι → Measure (Future A)} {ε : ℝ}

def Draw.sampling (d : Draw p q r η n K) (hℓ : 0 < ℓ) (e : Ends p ν ε η) (u : Scales K) :
    Sampling p η := by
  classical
  exact {
    h := rawLength ℓ n
    K := K
    c := u.c
    positive := raw_pos hℓ n
    guard := d.guard
    scale := u.scale
    symbol := Word A ℓ
    visible := ↥(positions n) → Word A ℓ
    X := chosen ℓ n
    V := surroundings ℓ n
    weights := q
    r := r
    exponent := d.ρ
    rate := d.positive.le
    strong := d.strong
    G := d.G
    measurable := d.measurable
    small := d.small
    tests := d.tests
    index := ι
    ν := ν
    margin := ε
    ends := e
    C := u.C
    cost := u.cost
    profile := u.profile
    decreasing := u.decreasing
    nonneg := u.nonneg
    decay := u.decay
    err := u.err
    negligible := u.negligible }

end CutOverlaps.Slots
