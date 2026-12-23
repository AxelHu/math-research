import CutOverlaps.PacketGainChargesWord

/-! A positive-length original product for each atom of an arbitrary
finite law gives a genuine interval source. Its alphabet and measure
are preserved definitionally for subsequent sampling arguments. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

def Invariant (G : Generators σ) (K : Set unitInterval) : Prop :=
  ∀ i, MapsTo (G.restrict i) K K

omit [Fintype σ] [Nonempty σ] in
theorem invariant_of_equation
    (h : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z) :
    Invariant G K :=
  fun i x hx => (h _).mpr ⟨i,x,hx,rfl⟩

theorem invariant_product (h : Invariant G K) {g : LipEnd unitInterval}
    (hg : g ∈ G.family.system.maps n) : MapsTo (fun x => g • x) K K := by
  induction n generalizing g with
  | zero =>
    have eq : g = 1 := Finset.mem_one.mp (by simpa only [System.maps,pow_zero] using hg)
    rw [eq]
    exact mapsTo_id _
  | succ n ih =>
    obtain ⟨w,hw,i,rfl⟩ := last_letter hg
    exact (ih hw).comp (h i)

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

def original (g : Scale.Support G.family.system n) : ℝ → ℝ :=
  (analytic_product G analytic g.property).choose

theorem original_eq (g : Scale.Support G.family.system n) (z : unitInterval) :
    original G analytic g z = evaluate g.val z :=
  ((analytic_product G analytic g.property).choose_spec.1.agrees z).symm

theorem original_slope (g : Scale.Support G.family.system n) (pos : 0 < n)
    (z : unitInterval) : 0 < |deriv (original G analytic g) z| ∧
      |deriv (original G analytic g) z| < 1 := by
  have e : Extends (fun x => g.val • x) (original G analytic g) :=
    (analytic_product G analytic g.property).choose_spec.1
  have h := (raw_charge g.property).derivative e z
  have sl := G.family.system.scale_bounds g.property
  refine ⟨pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity),
    (e.deriv_le z).trans_lt (sl.2.trans_lt ?_)⟩
  exact pow_lt_one₀ G.family.system.hi_pos.le G.hi_lt pos.ne'

theorem original_preserves (h : Invariant G K) (g : Scale.Support G.family.system n) :
    MapsTo (original G analytic g) (ambient K) (ambient K) := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨g.val • z,invariant_product h g.property hz,(original_eq G analytic g z).symm⟩

variable [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [Nonempty B]

def wordSource (h : Invariant G K) (ν : Measure B) [IsProbabilityMeasure ν]
    (length : B → ℕ) (record : ∀ b, Scale.Support G.family.system (length b))
    (actual : ∀ b, 0 < length b) (slots : ℕ) (live : 0 < slots) : Source K where
  A := B
  ν := ν
  f b := original G analytic (record b)
  sys := ⟨fun b x hx => by
      have eq : original G analytic (record b) x = evaluate (record b).val ⟨x,hx⟩ :=
        original_eq G analytic (record b) ⟨x,hx⟩
      rw [eq]
      exact ((record b).val • (⟨x,hx⟩ : unitInterval) : unitInterval).property,
    fun b => (analytic_product G analytic (record b).property).choose_spec.2,
    fun b x hx => original_slope G analytic (record b) (actual b) ⟨x,hx⟩⟩
  forward b := original_preserves G analytic h (record b)
  slots := slots
  pos := live

end DistinctPressure.PacketGain
