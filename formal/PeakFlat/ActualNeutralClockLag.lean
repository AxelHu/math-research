import PeakFlat.ClockFrequencyOrbit
import PeakFlat.ActualMeshRate
import PeakFlat.ClockCentralPower
import PeakFlat.NeutralWordPhaseLag

/-! The original Fourier recurrence and the central positive power
of a zero-translation letter give the square-summable real phase
lags to which the P.V. theorem is applied. -/
noncomputable section
namespace PeakFlat.ActualNeutralClockLag
open MeasureTheory Filter Topology Finset
open PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate
  PeakFlat.DiscreteClockWords PeakFlat.ClockCentralPower PeakFlat.ClockFrequencyOrbit
  PeakFlat.NeutralWordPhaseLag PeakFlat.RenewalWordSummability PeakFlat.LabeledRenewalPrimitivity
open scoped NNReal ENNReal RealInnerProductSpace
variable {G V I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]


omit [CompleteSpace V] in
theorem phase_of_inner (x y : V) : phase x y=PeakFlat.PhaseIntegerDistance.phase (inner ℝ y x) := by
  unfold phase PeakFlat.PhaseIntegerDistance.phase
  congr 1
  push_cast
  ring

private theorem repeated_word_action {K₁ : Type*} (R : I→Equiv.Perm K₁)
    (i : I) (m : ℕ) (k : K₁) :
    wordEnd R (List.replicate m (.inl i)) k=wordState R (List.replicate m i) k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ,wordEnd,wordState,ih]

private theorem repeated_word_clock (d : I→ℕ) (i : I) (m : ℕ) :
    wordClock d (List.replicate m (.inl i))=m*(d i:ℤ) := by
  induction m with
  | zero => simp [wordClock]
  | succ m ih => simp only [List.replicate_succ,wordClock,ih,Nat.cast_succ]; ring

private theorem repeated_word_group (g : I→G) (i : I) (m : ℕ) :
    wordGroup g (List.replicate m (.inl i))=(g i)^m := by
  induction m with
  | zero => simp [wordGroup]
  | succ m ih => simp only [List.replicate_succ,wordGroup,ih,pow_succ']

theorem central_neutral_clock_word
    (clk : G→ℤ) (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y)
    (A : G) (hA : clk A=1) [Fintype (K clk)] (g : I→G) (d : I→ℕ)
    (hg : ∀ i,clk (g i)=d i) (i₀ : I) (hd₀ : 0<d i₀)
    (a : ℤ→K clk→I→ℂ) (ha : ∀ n k,a n k i₀=1) :
    let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
    ∃ w : List I,0<wordDuration d w ∧
      (∀ k,wordState R w k=k) ∧ ∀ n k,wordPhase d R a w n k=1 := by
  obtain ⟨P,L,hP,hL,hPow,hCent⟩ := label_power_is_central_shift clk hOne hMul A
    (g i₀) hA (d i₀) hd₀ (hg i₀)
  dsimp only
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  let w := List.replicate P i₀
  let W : List (I⊕I) := List.replicate P (.inl i₀)
  have hW : wordGroup g W=A^L := by dsimp [W]; rw [repeated_word_group,hPow]
  have hLP : (P:ℤ)*(d i₀:ℤ)=L := by
    have hWClock := clock_word clk hOne hMul d g hg W
    rw [hW] at hWClock
    have H (n : ℕ) : clk (A^n)=(n:ℤ) := by
      induction n with
      | zero => simpa only [pow_zero,Nat.cast_zero] using hOne
      | succ n ih => rw [pow_succ,hMul,ih,hA,Nat.cast_succ]
    rw [H] at hWClock
    exact ((repeated_word_clock d i₀ P).symm.trans hWClock.symm)
  have hWD (n : ℕ) : wordDuration d (List.replicate n i₀)=n*d i₀ := by
    induction n with
    | zero => simp [wordDuration]
    | succ n ih => simp only [List.replicate_succ,wordDuration,ih,Nat.succ_mul,add_comm]
  refine ⟨w,by simpa only [w,hWD] using Nat.mul_pos hP hd₀,?_,?_⟩
  · intro k
    apply Subtype.ext
    have he := word_action clk hOne hMul A hA d g hg W k
    change (wordEnd R W k).val=_ at he
    rw [repeated_word_action R,show wordClock d W=(L:ℤ) from
      (repeated_word_clock d i₀ P).trans hLP,hW,zpow_neg,zpow_natCast,mul_assoc,←(hCent k.val).eq,←mul_assoc,
      inv_mul_cancel,one_mul] at he
    exact he
  · have H (p : ℕ) (n : ℤ) (k : K clk) : wordPhase d R a (List.replicate p i₀) n k=1 := by
      induction p generalizing n k with
      | zero => rfl
      | succ p ih => simp only [List.replicate_succ,wordPhase,ha,ih,mul_one]
    exact H P

variable [Fintype I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [Group G] in
theorem square_summable_genuine_neutral_lags
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : I→ℝ) (A : I→V→L[ℝ] V) (b : I→V) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (clk : G→ℤ) [Fintype (K clk)] (R : I→Equiv.Perm (K clk))
    (ω : ℤ→K clk→V) (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    {θ : ℝ} (hθ : 0<θ) (hM : ∀ k,Tendsto (fun n : ℕ=>‖fourier ν (ω n k)‖) atTop (𝓝 θ))
    (w : List I) (hState : ∀ k,wordState R w k=k)
    (hPhase : ∀ n k,wordPhase d R (fun n k i=>phase (ω n k) (b i)) w n k=1)
    (k : K clk) (i : I) :
    let f := fun n : ℤ=>inner ℝ (b i) (ω n k)
    Summable (fun n : ℕ=>‖PeakFlat.PhaseIntegerDistance.phase
      (f ((n:ℤ)+wordDuration d w)-f n)-1‖^2) := by
  dsimp only
  let z (n : ℤ) (k : K clk) := fourier ν (ω n k)
  let a (n : ℤ) (k : K clk) (i : I) := phase (ω n k) (b i)
  have hRec (n : ℤ) (k : K clk) : ∑ i,(p i:ℂ)*(a n k i*z (n-d i) (R i k))=z n k := by
    symm
    change fourier ν (ω n k)=_
    rw [fourier_similarity_equation univ p A b ν (fun i _=>(hp i).le) hν]
    simp only [a,z,hω,mul_assoc]
  have hA (n : ℤ) (k : K clk) (i : I) : ‖a n k i‖=1 := phase_norm _ _
  let m := wordDuration d ([i]++w)
  have hT : Tendsto (fun n : ℕ=>n-m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro u
    exact (eventually_ge_atTop (u+m)).mono (fun n hu=>by omega)
  have hRes : ∀ᶠ n : ℕ in atTop,θ/2≤‖z ((n:ℤ)-m) (R i k)‖ := by
    filter_upwards [((hM (R i k)).comp hT).eventually_const_lt (by linarith : θ/2<θ),
      eventually_ge_atTop m] with n hn hmₙ
    rw [←Nat.cast_sub hmₙ]
    exact hn.le
  exact neutral_return_phase_lag d R z a (fun n=>inner ℝ (b i) (ω n k)) i k w hA
    (renewal_edge_summable p d R z a hm hp (fun _ _=>fourier_norm_le_one _ _) hA hRec)
    hState hPhase (fun n=>phase_of_inner _ _) (half_pos hθ) hRes

#print axioms central_neutral_clock_word
#print axioms square_summable_genuine_neutral_lags
end PeakFlat.ActualNeutralClockLag
