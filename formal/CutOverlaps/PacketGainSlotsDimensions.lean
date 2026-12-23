import CutOverlaps.PacketGainSlotsTrials

/-! Conditional endpoint with no packet family among its inputs.
The separated branch uses only the single-segment clock. The
recycling branch needs one law for the slots and one uniform
exponential probability bound, not a common density or length
bound on the old packets. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter Topology Defect Pressure.Covers
open scoped ENNReal

variable (G : Generators σ) (K : Set unitInterval)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K)

def Branches : Prop :=
  ∀ small : (dimH K).toReal < 1,
    let law := G.family.system.law_admissible ENNReal.toReal_nonneg small.le
    Singles G analytic h law ∨ ∃ (S : SlotLaw G) (κ : ℝ),
      0 ≤ κ ∧ κ < 1 ∧
      ∃ᶠ b : ℕ in atTop, ∀ hb : 0 < (b:ℝ), S.Trials analytic h law κ b hb

def anySlot : SlotLaw G where
  A := Unit
  ν := Measure.dirac ()
  length := 1
  positive := Nat.one_pos
  spell _ := Classical.choice (Scale.support_nonempty _ _)

theorem select_slot (tests : Branches G K analytic h) :
    ∃ S : SlotLaw G, Experiments G K analytic h S.Admits := by
  by_cases small : (dimH K).toReal < 1
  · rcases tests small with direct | ⟨S,κ,nonneg,tiny,trial⟩
    · exact ⟨anySlot G,fun _ => Or.inl direct⟩
    have card : (0:ℝ) < G.family.system.letters.card :=
      Nat.cast_pos.mpr G.family.system.nonempty.card_pos
    have rate : ∀ᶠ b : ℕ in atTop, κ^b ≤ ((G.family.system.letters.card:ℝ)^2*8)⁻¹ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg tiny).eventually
        (ge_mem_nhds (by positivity))
    obtain ⟨b,works,pos,fast⟩ := (trial.and_eventually
      ((eventually_gt_atTop 0).and rate)).exists
    have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr pos
    exact ⟨S,fun _ => Or.inr ⟨b,hb,S.triples analytic h _ hb nonneg tiny.le fast (works hb)⟩⟩
  exact ⟨anySlot G,fun lt => (small lt).elim⟩

theorem slot_inputs (compact : IsCompact K) (live : K.Nonempty)
    (test : Branches G K analytic h) :
    ∃ S : SlotLaw G, Nonempty (Inventory G (K := K) S.Admits) ∧
      Profile.Inputs G K (fun i : Inventory G (K := K) S.Admits => i.1.data) := by
  obtain ⟨S,experiments⟩ := select_slot G K analytic h test
  exact ⟨S,S.starts analytic h,
    experiment_inputs G K analytic h S.Admits compact live experiments⟩

theorem slot_dimensions (compact : IsCompact K) (live : K.Nonempty)
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (test : Branches G K analytic (invariant_of_equation hinv)) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  obtain ⟨S,init,inputs⟩ := slot_inputs G K analytic (invariant_of_equation hinv)
    compact live test
  exact Profile.pressure_and_dimensions G K hinv live inputs

end DistinctPressure.PacketGain
