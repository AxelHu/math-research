import MultiplicativeConvolutions.CanonicalSpareDecay
import MultiplicativeConvolutions.PolylogStateLoss

/-! The actual resampled representative and its possibly correlated root state may be taken on a fixed original cylinder. At t = 2 log R the polynomially many possible states preserve a power exceptional mass. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualCylinderFourierException
open MultiplicativeConvolutions.CanonicalSpareDecay
open MultiplicativeConvolutions.PolylogStateLoss
open MultiplicativeConvolutions.OriginalStateDiscard
open MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.RepresentativeDiscard
open scoped ENNReal
open Set Filter MeasureTheory Matrix
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.StateDiagonalEquivalence
open MultiplicativeConvolutions.HeterogeneousAnnularDecay
open MultiplicativeConvolutions.AnnularEventMeasurability
open MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.SourceClockBounds
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (u v : ∀ i,Fin (m i)) {h : ℕ} (hh : 1<h) {q : ℕ}

include hAff in
theorem conditioned_fourier_power (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    (hgap : ∀ i,pairGap (b i) (s i) (u i) (v i)≠0)
    {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (hrank : ∀ w : I→ℝ,‖w‖=1 → ∃ z∈Ω,∀ y : Fin q→ℝ,∃ x,w ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y)
    (hFull : ∀ x∈K,LinearIndependent ℝ (differentialMatrix F x).row) {l k : ℝ} (hl : 0<l) :
    ∃ δ c M : ℝ,0<δ ∧ 0<c ∧ 0<M ∧
      let ρ := fun i=>encodedBlockMeasure h (μ i)
      let sm := fun i=>encodedSlope (h:=h) (s i)
      let q₀ := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha
      let Hm := fun i j=>block_time_min (s i) (fun j=>(hs i j).1) (hA i) (h:=h) j
      let Src := fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
      ∀ (t₀ : ℝ) (x₀ : Path (fun i=>Fintype.card (Fin h→Fin (m i)))),
      let A := {x | key sm q₀ Hm t₀ x=key sm q₀ Hm t₀ x₀}
      ∀ᶠ R : ℝ in atTop,((condition (pathLaw ρ) A).prod (pathLaw ρ))
        {z | (point Src z.1,z.2)∈bad b s u v hh ((h:ℝ)*W) K F (l*R) (k*R) (R^(-δ)) (advance sm q₀ Hm (2*Real.log R) (origin I) z.1)}≤
          ((pathLaw ρ) A)⁻¹*ENNReal.ofReal (M*R^(-c)) := by
  obtain ⟨δ,c,M,R₀,hδ,hc,hM,hR₀,hd⟩ := block_annular C μ b s hAff u v hh hs hp hn hgap ha hA hW₀ hW hΩ hcΩ hK hKΩ F hF hrank hFull (k:=k) hl
  refine ⟨δ,c/2,M,hδ,half_pos hc,hM,?_⟩
  intro ρ sm q₀ Hm Src t₀ x₀ A
  haveI ph : IsProbabilityMeasure (pathLaw ρ) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (ρ i))))
  have he (i) : rawLaw (Src i) (ρ i)=rawLaw (C i) (μ i) := blocked_rawLaw (C i) (zero_lt_one.trans hh) (μ i)
  have hs' : sourceLaw Src ρ=sourceLaw C μ := by unfold sourceLaw;rw [funext he]
  let d₀ := ∑ i,Fintype.card (Fin h→Fin (m i))
  filter_upwards [eventually_ge_atTop R₀,power_price q₀ hc d₀] with R hR hprice
  let B := bad b s u v hh ((h:ℝ)*W) K F (l*R) (k*R) (R^(-δ))
  have hR1 := hR₀.trans hR
  have H := original_discard Src ρ sm (fun i j=>blockSlope_ne_zero (s i) (fun j=>(hs i j).1) (decode j))
    (fun i j=>(ENNReal.toReal_pos_iff.mp (block_weight_positive (μ i) (hp i) j)).1)
    q₀ Hm (mul_nonneg (Nat.cast_nonneg _) hW₀.le) (fun i j=>block_time_max (s i) (fun j=>(hs i j).1) (hW i) j)
    t₀ x₀ (2*Real.log R) (mul_nonneg (by norm_num) (Real.log_nonneg hR1)) (pathLaw ρ) B
    (fun d hv=>(hd R hR d hv).1) (ENNReal.ofReal (M*R^(-c))) (fun d hv=>by rw [hs'];exact (hd R hR d hv).2)
  refine H.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  let N := (⌈2*Real.log R/((h:ℝ)*a)⌉₊+1)^d₀
  change (N:ℝ≥0∞)*ENNReal.ofReal (M*R^(-c))≤ENNReal.ofReal (M*R^(-(c/2)))
  rw [←ENNReal.ofReal_natCast N,←ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  have hN : (N:ℝ)*R^(-c)≤R^(-(c/2)) := by simpa only [N,Nat.cast_pow] using hprice
  nlinarith only [mul_le_mul_of_nonneg_left hN hM.le]
end MultiplicativeConvolutions.ActualCylinderFourierException
