import CutOverlaps.PastProfile

/-! The prefix translation and the infinite coded point are within
one mesh unit for all paths, including after conditioning. This
uniform choice requires only the strictly positive letter clock. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)

variable (i R : ℕ) {k : ℕ} (L : Path A → K → Fin 7)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem code_close (long : ⌈k/r.lo⌉₊ ≤ R) (u : Mode K) (x : Path A) :
    (2:ℝ)^k * dist (observed r norm u x)
      (view u (observation s c i R (record i R L x))) ≤ 2 := by
  rw [observed,observation_eq]
  have hi : k ≤ Natural.L s R x := by
    rw [Natural.floor]
    exact Nat.le_floor (((div_le_iff₀ r.positive).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr long))).trans
      ((mul_comm _ _).le.trans (Natural.duration r R x).1))
  have close : (2:ℝ)^k * dist (Natural.code r norm x) (Natural.B s c R x) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (Natural.error r norm x R) (by positivity)).trans
    rw [Phase.period,Components.tolerance_nat,div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),
      one_mul]
    exact pow_le_pow_right₀ (by norm_num) hi
  apply (mul_le_mul_of_nonneg_left (view_dist _ _ _) (by positivity)).trans
  linarith only [close]

variable (hL : Measurable L)

include hL in
theorem code_price (long : ⌈k/r.lo⌉₊ ≤ R) (u : Mode K) (C : Set (Sample A K i R))
    (live : 0 < (law p i R L).real C) :
    let Q := law p i R L
    letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
      (recorded i R L hL).aemeasurable
    let d := Kernel.sample Q C
    entropy (ProbabilityTheory.cond p.law ((record i R L) ⁻¹' C)) Set.univ
      (actualGrid r norm k u) (blank _) ≤
      H d.mass k (fun z => view u (observation s c i R (d.value z))) + truncation K := by
  let Q := law p i R L
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (recorded i R L hL).aemeasurable
  let mp := preserves p i R L hL
  let U := (record i R L) ⁻¹' C
  letI : IsProbabilityMeasure (ProbabilityTheory.cond p.law U) :=
    ProbabilityTheory.cond_isProbabilityMeasure (pull_positive mp C live)
  let X w := view u (observation s c i R w)
  let Y x := X (record i R L x)
  let g w := (Natural.grid K).cell k (X w)
  let D := (label g).read mp.measurable
  have b := read_near (observed r norm u) k (observed_meas r norm u) (observed_bound r norm u)
    Y D (fun _ _ eq => eq) (code_close r norm i R L long u) (ProbabilityTheory.cond p.law U)
  exact b.trans_eq (congrArg (· + truncation K) (kernel_price mp C live g))

end CutOverlaps.Dictionary.Past
