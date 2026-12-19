import PeakFlat.Rates
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! The geometric and counting passage from individual renewal
peaks to a lower bound on a genuine Fourier superlevel set. -/
noncomputable section
namespace PeakFlat.Packing

open Finset MeasureTheory Metric Set
open scoped ENNReal symmDiff NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V]

theorem sum_prior_norm (ξ : ℕ → V) (h : ∀ i, 4*‖ξ i‖≤‖ξ (i+1)‖) (n : ℕ) :
    (∑ i ∈ range n, ‖ξ i‖) ≤ ‖ξ n‖/3 := by
  induction n with
  | zero => simpa only [range_zero,sum_empty] using div_nonneg (norm_nonneg (ξ 0)) (by norm_num)
  | succ n ih => rw [sum_range_succ]; linarith only [ih,h n]

theorem norm_ge_first (ξ : ℕ → V) (h : ∀ i, 4*‖ξ i‖≤‖ξ (i+1)‖) (n : ℕ) :
    ‖ξ 0‖ ≤ ‖ξ n‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => linarith only [ih,h n,norm_nonneg (ξ n)]

def position (ξ : ℕ → V) (s : Finset ℕ) := ∑ i∈s, ξ i

theorem position_norm_bound (ξ : ℕ → V) (h : ∀ i, 4*‖ξ i‖≤‖ξ (i+1)‖)
    {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range (n+1)) :
    ‖position ξ s‖ ≤ (4/3:ℝ)*‖ξ n‖ := by
  unfold position
  calc
    _ ≤ ∑ i∈s, ‖ξ i‖ := norm_sum_le _ _
    _ ≤ ∑ i∈range (n+1), ‖ξ i‖ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => norm_nonneg _)
    _ ≤ _ := by rw [sum_range_succ]; linarith [sum_prior_norm ξ h n]

theorem separated_lacunary_positions (ξ : ℕ → V)
    (h : ∀ i, 4*‖ξ i‖≤‖ξ (i+1)‖) (h0 : 4≤‖ξ 0‖)
    (s t : Finset ℕ) (hst : s≠t) :
    1 ≤ dist (position ξ s) (position ξ t) := by
  let Δ := s ∆ t
  have hΔ : Δ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hE => hst (Finset.symmDiff_eq_empty.mp hE))
  let j := Δ.max' hΔ
  have hj : j∈Δ := Finset.max'_mem _ _
  have hmax : ∀ i∈Δ, i≤j := by intro i hi; exact Finset.le_max' _ _ hi
  let c (i : ℕ) : V := (if i∈s then ξ i else 0)-(if i∈t then ξ i else 0)
  have hcs : ∑ i∈Δ, c i = position ξ s-position ξ t := by
    classical
    have hu : ∑ i∈s∪t, c i = position ξ s-position ξ t := by
      simp only [c,sum_sub_distrib,sum_ite_mem,position]
      rw [Finset.inter_eq_right.mpr subset_union_left,Finset.inter_eq_right.mpr subset_union_right]
    rw [←hu]
    apply sum_subset
    · intro i hi
      simpa only [Δ, Finset.mem_symmDiff,Finset.mem_union] using
        (show i∈s ∨ i∈t from by
          rw [show Δ=s∆t from rfl,Finset.mem_symmDiff] at hi
          exact hi.imp And.left And.left)
    · intro i _ hi
      by_cases hs : i∈s <;> by_cases ht : i∈t
      · simp [c,hs,ht]
      · exact False.elim (hi (by simp [Δ, Finset.mem_symmDiff, hs,ht]))
      · exact False.elim (hi (by simp [Δ, Finset.mem_symmDiff, hs,ht]))
      · simp [c,hs,ht]
  have hc (i : ℕ) : ‖c i‖ ≤ ‖ξ i‖ := by
    by_cases hs : i∈s <;> by_cases ht : i∈t <;> simp [c,hs,ht,norm_nonneg]
  have hjc : ‖c j‖ = ‖ξ j‖ := by
    rcases Finset.mem_symmDiff.mp hj with h|h
    · simp [c,h.1,h.2]
    · simp [c,h.1,h.2]
  have hsub : Δ.erase j ⊆ range j := by
    intro i hi
    exact mem_range.mpr (lt_of_le_of_ne (hmax i (mem_of_mem_erase hi)) (ne_of_mem_erase hi))
  have htail : ‖∑ i∈Δ.erase j, c i‖ ≤ ‖ξ j‖/3 :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hc i).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg _)).trans
        (sum_prior_norm ξ h j)))
  have hsum := sum_erase_add Δ c hj
  rw [hcs] at hsum
  have htri : ‖c j‖ ≤ dist (position ξ s) (position ξ t) + ‖∑ i∈Δ.erase j, c i‖ := by
    rw [dist_eq_norm,←hsum]
    simpa only [add_sub_cancel_left] using norm_sub_le ((∑ i∈Δ.erase j, c i)+c j)
      (∑ i∈Δ.erase j, c i)
  linarith [htri,htail,hjc,norm_ge_first ξ h j]


/-- A geometric lower bound for the actual superlevel set,
not just a discrete count of centers. The renewal argument
supplies the high Fourier values at the chosen subset sums. -/
theorem spectral_volume_lower [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (ξ : ℕ → V) (hξ : ∀ i, 4*‖ξ i‖≤‖ξ (i+1)‖) (h0 : 4≤‖ξ 0‖)
    (n k : ℕ) (T ρ r : ℝ) (hr : 0<r)
    (hr₁ : r≤1/2) (hrT : r≤T/2) (hR : ‖ξ n‖≤T/3)
    (f : V → ℂ) (L : ℝ≥0) (hf : LipschitzWith L f) (hrL : (L:ℝ)*r≤ρ)
    (hPeaks : ∀ s∈powersetCard k (range (n+1)), 2*ρ≤‖f (position ξ s)‖) :
    ((n+1).choose k : ℝ≥0∞)*volume (ball (0:V) r) ≤
      volume {x : V | ‖x‖≤T ∧ ρ≤‖f x‖} := by
  classical
  let B := powersetCard k (range (n+1))
  let z (s : Finset ℕ) := position ξ s
  have hsep : (↑B : Set (Finset ℕ)).PairwiseDisjoint (fun s => ball (z s) r) := by
    intro s _ t _ hst
    refine disjoint_left.mpr fun x hs ht => ?_
    have hL := separated_lacunary_positions ξ hξ h0 s t hst
    have H := dist_triangle_right (z s) (z t) x
    have hs' : dist x (z s)<r := mem_ball.mp hs
    have ht' : dist x (z t)<r := mem_ball.mp ht
    rw [dist_comm (z s) x,dist_comm (z t) x] at H
    change 1≤dist (z s) (z t) at hL
    linarith
  have hSub : (⋃ s∈B, ball (z s) r) ⊆ {x : V | ‖x‖≤T ∧ ρ≤‖f x‖} := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨s,hs,hxs⟩
    have hsd : s ⊆ range (n+1) := (mem_powersetCard.mp hs).1
    have hz : ‖z s‖≤T/2 := by linarith [position_norm_bound ξ hξ hsd]
    have hd : dist x (z s) < r := mem_ball.mp hxs
    have hfx : ‖f (z s)‖≤‖f x‖+(L:ℝ)*r := by
      have hn := hf.dist_le_mul (z s) x
      rw [dist_comm (z s) x,dist_eq_norm] at hn
      have htri := norm_add_le (f (z s)-f x) (f x)
      rw [sub_add_cancel] at htri
      calc
        _ ≤ ‖f (z s)-f x‖+‖f x‖ := htri
        _ ≤ (L:ℝ)*r+‖f x‖ := add_le_add
          (hn.trans (mul_le_mul_of_nonneg_left hd.le L.coe_nonneg)) le_rfl
        _ = _ := add_comm _ _
    refine ⟨?_,by linarith [hPeaks s hs]⟩
    rw [← dist_zero_right]
    linarith [dist_triangle x (z s) 0,hd.le,show dist (z s) 0=‖z s‖ from dist_zero_right (z s)]
  have hVol : volume (⋃ s∈B, ball (z s) r) =
      ((n+1).choose k : ℝ≥0∞)*volume (ball (0:V) r) := by
    rw [measure_biUnion_finset hsep (fun _ _ => isOpen_ball.measurableSet)]
    have he (s : Finset ℕ) : volume (ball (z s) r) = volume (ball (0:V) r) := by
      rw [InnerProductSpace.volume_ball,InnerProductSpace.volume_ball]
    simp_rw [he,sum_const,nsmul_eq_mul]
    congr 1
    simp [B,card_powersetCard]
  rw [← hVol]
  exact measure_mono hSub


theorem phase_lipschitz : LipschitzWith 2 (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hc := Real.lipschitzWith_cos.dist_le_mul a b
  have hs := Real.lipschitzWith_sin.dist_le_mul a b
  simp only [NNReal.coe_one,one_mul,dist_eq_norm] at hc hs
  rw [dist_eq_norm (Complex.exp ((a:ℂ)*Complex.I)) (Complex.exp ((b:ℂ)*Complex.I))]
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
    show ((Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I)-
      ((Real.cos b:ℂ)+(Real.sin b:ℂ)*Complex.I) =
      (↑(Real.cos a-Real.cos b):ℂ)+(↑(Real.sin a-Real.sin b):ℂ)*Complex.I by
        push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  simp only [NNReal.coe_ofNat,dist_eq_norm]
  linarith

theorem compact_charFun_lipschitz [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ] (R : ℝ≥0)
    (hR : ∀ᵐ y ∂μ, ‖y‖≤R) : LipschitzWith (2*R) (charFun μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  let f (x : V) := Complex.exp ((⟪x,a⟫:ℝ)*Complex.I)
  let g (x : V) := Complex.exp ((⟪x,b⟫:ℝ)*Complex.I)
  have hi (v : V) : Integrable (fun x : V => Complex.exp ((⟪x,v⟫:ℝ)*Complex.I)) μ :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const))).stronglyMeasurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I ⟪x,v⟫).le)
  rw [dist_eq_norm,charFun_apply,charFun_apply,← integral_sub (hi a) (hi b)]
  change ‖∫ x, f x-g x ∂μ‖ ≤ _
  have hnorm : (fun x => ‖f x-g x‖) ≤ᵐ[μ] (fun _ => (2*(R:ℝ))*dist a b) :=
    hR.mono fun x hx => by
      have hp := phase_lipschitz.dist_le_mul ⟪x,a⟫ ⟪x,b⟫
      simp only [NNReal.coe_ofNat,dist_eq_norm,Real.norm_eq_abs,← inner_sub_right] at hp
      calc
        _ ≤ (2:ℝ)*|⟪x,a-b⟫| := hp
        _ ≤ 2*(‖x‖*‖a-b‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (a-b)) (by norm_num)
        _ ≤ 2*((R:ℝ)*‖a-b‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (by norm_num)
        _ = _ := by rw [dist_eq_norm]; ring
  exact (norm_integral_le_integral_norm _).trans (by
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat,integral_const, probReal_univ,
      one_smul] using integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const ((2*(R:ℝ))*dist a b)) hnorm)

/-- Exact elementary count used in the lower spectrum exponent. -/
theorem ratio_pow_le_choose {N k : ℕ} (hkN : k≤N) :
    ((N:ℝ)/(k:ℝ))^k ≤ (N.choose k : ℝ) := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero => omega
    | succ n =>
      have hkn : k≤n := by omega
      have hStep : ((n+1:ℕ):ℝ)*(n.choose k : ℝ) =
          (((n+1).choose (k+1) : ℕ) : ℝ)*(k+1:ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      simp only [Nat.cast_succ]
      rw [pow_succ]
      have hRate : (n+1:ℝ)/(k+1:ℝ) * (n.choose k : ℝ) = ((n+1).choose (k+1) : ℝ) := by
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff (by positivity : (k+1:ℝ)≠0)).mpr
        simpa only [Nat.cast_add,Nat.cast_one] using hStep
      rw [← hRate,mul_comm ((n+1:ℝ)/(k+1:ℝ)) _]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hk : k=0
      · simp [hk]
      have hq : (n+1:ℝ)/(k+1:ℝ) ≤ (n:ℝ)/(k:ℝ) := by
        apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hk)).mpr
        have : (k:ℝ) ≤ n := Nat.cast_le.mpr hkn
        linarith
      exact (pow_le_pow_left₀ (by positivity) hq k).trans (ih hkn)


/-- For an actual compactly supported probability, a collection of
renewal peaks gives explicit volumes at the original threshold. -/
theorem compact_characteristic_packing
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (μ : Measure V) [IsProbabilityMeasure μ] (R : ℝ≥0)
    (hRμ : ∀ᵐ y ∂μ, ‖y‖≤R)
    (ξ : ℕ → V) (hξ : ∀ i, 4*‖ξ i‖≤‖ξ (i+1)‖) (h0 : 4≤‖ξ 0‖)
    (n k : ℕ) (T ρ : ℝ) (hT : 1≤T) (hρ : 0<ρ) (hρ' : ρ≤1/2)
    (hR : ‖ξ n‖≤T/3)
    (hPeaks : ∀ s∈powersetCard k (range (n+1)), 2*ρ≤‖charFun μ (position ξ s)‖) :
    ((n+1).choose k : ℝ≥0∞)*volume (ball (0:V) (ρ/(2*(R:ℝ)+1))) ≤
      volume {x : V | ‖x‖≤T ∧ ρ≤‖charFun μ x‖} := by
  let r := ρ/(2*(R:ℝ)+1)
  have hr : 0<r := by dsimp [r]; positivity
  have hb : r≤ρ := div_le_self hρ.le (by linarith [R.coe_nonneg])
  have hL : ((2*R:ℝ≥0):ℝ)*r≤ρ := by
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    dsimp [r]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(R:ℝ)+1)).mpr
    nlinarith
  exact spectral_volume_lower ξ hξ h0 n k T ρ r hr (hb.trans hρ')
    (by linarith) hR (charFun μ) (2*R) (compact_charFun_lipschitz μ R hRμ) hL hPeaks

end PeakFlat.Packing
