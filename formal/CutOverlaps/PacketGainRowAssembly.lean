import CutOverlaps.PacketGainRowWindow
import CutOverlaps.PacketGainDirect

/-! From the geometric tests on actual independent records to the
distinct-map pressure principle. Resolution at the old anchor is
chosen before the packet length and the desired error tolerance. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Filter Topology

variable {ι : Type*} {family : ι → Source K} {b : ℝ}

def RowReuse (S : Pressure.System α) (p : ℕ → α → ℝ) (family : ι → Source K) (b : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ i : ι, ∀ J : ℕ, 0 < J →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
    ∃ c : ℕ, (family i).data.lyapunov < c ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
        ∃ (n : ℕ) (j : ι), N ≤ n ∧
          (family j).slots = (family i).data.copies b n * (family i).slots ∧
          ∃ _ : MetricSpace (Scale.Support S n),
            RowWindow S (p n) (family i) (family j) n ((family i).data.copies b n) J c θ ζ C τ

theorem RowReuse.rows (test : RowReuse S p family b) (hb : 0 < b)
    (target : ∀ n, S.Target n (p n)) :
    Scale.HasRows S (dimH K).toReal b (fun i => (family i).data) p := by
  intro θ hθ small i J hJ ζ hz tiny
  obtain ⟨c,fast,C,hC,tests⟩ := test θ hθ small i J hJ ζ hz tiny
  refine ⟨C + 4 * three,add_nonneg hC (mul_nonneg (by norm_num) three_nonneg),?_⟩
  intro τ ht N
  have half := half_pos ht
  have absorb : ∀ᶠ n : ℕ in atTop, three ≤ τ/2*n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (three / (τ/2)))] with n large
    exact (div_le_iff₀' half).mp large
  obtain ⟨N₀,later⟩ := eventually_atTop.1
     ((recovery_threshold (family i) hb half fast).and ((Source.eventual_room hz tiny).and absorb))
  obtain ⟨n,j,hn,slots,d,window⟩ := tests (τ/2) half (max N N₀)
  letI := d
  obtain ⟨old,fit,enough⟩ := later n (by omega)
  obtain ⟨x,err,trial⟩ := window.run half (target n) small tiny fit old
  refine ⟨n,j,(family j).track,x,by omega,slots,?_,d,trial⟩
  exact fun t lt => (err t lt).trans (by linarith only [enough])

open Pressure Pressure.Interval Pressure.Covers
open scoped ENNReal

variable {σ : Type*} [Fintype σ] [Nonempty σ]
    (G : Generators σ) (K : Set unitInterval) (family : ι → Source K)

def RowGeometry : Prop :=
  let D := (dimH K).toReal
  let S := G.family.system
  D < 1 → Direct S K (S.law D) ∨ ∃ b > 0, RowReuse S (S.law D) family b

theorem row_inputs (compact : IsCompact K) (live : K.Nonempty) (test : RowGeometry G K family) :
    Profile.Inputs G K (fun i => (family i).data) := by
  intro hD
  rcases test hD with direct | ⟨b,hb,reuse⟩
  · exact Or.inl (direct.single compact live)
  · exact Or.inr ⟨b,hb,fun i => (family i).supported compact live,reuse.rows hb
      (G.family.system.law_admissible ENNReal.toReal_nonneg hD.le)⟩

theorem row_dimensions [Nonempty ι] (compact : IsCompact K) (live : K.Nonempty)
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (test : RowGeometry G K family) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) :=
  Profile.pressure_and_dimensions G K hinv live (row_inputs G K family compact live test)

end DistinctPressure.PacketGain
