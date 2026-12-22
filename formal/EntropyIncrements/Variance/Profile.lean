import EntropyIncrements.Variance.Integration

/-!
# A separate pair of channels for each decomposition

The limit score on the full channel has a second description as the
integral of a pointwise second moment. This identifies the full channel
across decompositions without synchronizing their finite restrictions.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

open MeasureTheory Correlated
namespace Factor
universe u
variable (F : Factor.{u} ℝ)

abbrev partialSum (n : ℕ) := cutBlock F.X F.cuts n kept

theorem exists_profile (A : Finset Bool) :
    ∃ P : Profile (subsetEntropy F.w F.X A), ContDiff ℝ 1 P.M ∧
      ∀ t, Tendsto (fun n => fisher (F.wn n) (cutBlock F.X F.cuts n A) t)
        atTop (𝓝 (P.M t)) := by
  obtain ⟨P,_,hd,ht⟩ := block_profile_limit F.pos F.total F.finite
    (fun i => (F.stage i).present) (fun i => (F.stage i).mono)
    (fun i => (F.stage i).covers) F.X A
  exact ⟨P,hd,ht⟩

def profile (A : Finset Bool) := (F.exists_profile A).choose

theorem smooth (A : Finset Bool) : ContDiff ℝ 1 (F.profile A).M :=
  (F.exists_profile A).choose_spec.1

theorem full_limit (t : ℝ) :
    Tendsto (fun n => fisher (F.wn n) (F.Yn n) t) atTop (𝓝 ((F.profile univ).M t)) :=
  (F.exists_profile univ).choose_spec.2 t

theorem part_limit (t : ℝ) :
    Tendsto (fun n => fisher (F.wn n) (F.partialSum n) t) atTop (𝓝 ((F.profile kept).M t)) :=
  (F.exists_profile kept).choose_spec.2 t

theorem full_integral (t : ℝ) : (F.profile univ).M t = ∫ g, F.totalAt t g ∂std := by
  apply tendsto_nhds_unique (F.full_limit t)
  refine (F.raw_integral t).2.congr' (Eventually.of_forall fun n => ?_)
  rw [F.raw_identity, integral_energy _ (sample_memLp _ _ (F.wn_pos n) (F.wn_sum n) t)]
  rfl

def eta (t : ℝ) := (∫ g, F.baseAt t g ∂std) - (F.profile univ).M t ^ 2

def Q (t : ℝ) := ∫ g, F.gainAt t g ∂std

theorem eta_limit (t : ℝ) :
    Tendsto (fun n => remainder (F.wn n) (F.Yn n) t) atTop (𝓝 (F.eta t)) := by
  refine ((F.square_integral t).2.sub ((F.full_limit t).pow 2)).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [F.square_identity,remainder_eval (F.wn_pos n) (F.wn_sum n),norm2]

theorem Q_limit (t : ℝ) :
    Tendsto (fun n => projectedVar (F.v n) kept (sample (F.wn n) (F.Yn n) t))
      atTop (𝓝 (F.Q t)) := by
  refine (F.gain_integral t).2.congr' (Eventually.of_forall fun n => ?_)
  rw [F.increment_identity]
  exact projectedVar_integral (F.v_sum n) kept
    (sample_memLp _ _ (F.wn_pos n) (F.wn_sum n) t)

theorem eta_pos (t : ℝ) : 0 ≤ F.eta t :=
  ge_of_tendsto' (F.eta_limit t) (fun _ => norm2_nonneg _)

theorem Q_pos (t : ℝ) : 0 ≤ F.Q t :=
  ge_of_tendsto' (F.Q_limit t) (fun n => projectedVar_nonneg (F.v_pos n) kept _)

abbrev restricted (n : ℕ) (i : Bool) (a : F.alphabet n i) := F.X i a.1

theorem no_increase (t : ℝ) : (F.profile univ).M t ≤ (F.profile kept).M t := by
  refine le_of_tendsto_of_tendsto' (F.full_limit t) (F.part_limit t) fun n => ?_
  exact fisher_projection (F.wn_pos n) (F.wn_sum n)
    (blockSum_independent (F.v_sum n) (F.restricted n) kept)
    (blockSum_split (F.restricted n) kept) t

theorem pair_test (t q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    q * (F.profile univ).M t ^ 2 * (1 - (F.profile kept).M (t - log q / 2)) ≤
      (F.profile kept).M (t - log q / 2) * (F.Q t + q^2 * F.eta t) :=
  le_of_tendsto_of_tendsto'
    ((((F.full_limit t).pow 2).const_mul q).mul ((F.part_limit (t-log q/2)).const_sub 1))
    ((F.part_limit (t-log q/2)).mul ((F.Q_limit t).add ((F.eta_limit t).const_mul (q^2))))
    (fun n => block_test (F.v_pos n) (F.v_sum n) (F.restricted n) kept t q hq)

end Factor

end EntropyIncrements.Gauss.Factors
