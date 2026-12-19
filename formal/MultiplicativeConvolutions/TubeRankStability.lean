import MultiplicativeConvolutions.EuclideanRankTest
import MultiplicativeConvolutions.MaximalIncidenceTube

/-! Smallness on the actual tube forces the rank-detecting analytic
test to be small. The constants are uniform over every incidence plane
and every tested subspace. -/
noncomputable section
namespace MultiplicativeConvolutions.TubeRankStability
open Set Module
open scoped Classical InnerProductSpace BigOperators
open MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters
variable {I J : Type*} [Fintype I] [Fintype J]

theorem rank_star (U : Submodule ℝ (EuclideanSpace ℝ I)) : rankN U.starProjection=finrank ℝ U := by
  rw [rankN,Submodule.range_starProjection]

theorem large_family (l : ℕ) (hl : l<Fintype.card I) (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) :
    P∈family (Fintype.card I) (Fintype.card I-(l+1)) ↔ ∃ U : Submodule ℝ (EuclideanSpace ℝ I),P=U.starProjection ∧ l<finrank ℝ U := by
  constructor
  · intro hp
    obtain ⟨U,_,he⟩ := isStarProjection_iff_eq_starProjection.mp hp.1
    refine ⟨U,he,?_⟩
    have h := hp.2.2
    rw [he,←U.starProjection_orthogonal',rank_star] at h
    have hh := U.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at hh
    omega
  · rintro ⟨U,rfl,h⟩
    have hh := U.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at hh
    refine ⟨isStarProjection_starProjection,?_,?_⟩
    · rw [rank_star];omega
    · rw [←U.starProjection_orthogonal',rank_star];omega

theorem restriction_rank (D : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    rankN (D.comp U.starProjection)=finrank ℝ (LinearMap.range (D.toLinearMap.domRestrict U)) := by
  rw [rankN,ContinuousLinearMap.coe_comp,LinearMap.range_comp,Submodule.range_starProjection,LinearMap.range_domRestrict]

theorem complement_norm_le (Q : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (hQ : IsStarProjection Q) :
    ‖1-Q‖≤1 := by
  obtain ⟨V,_,hv⟩ := isStarProjection_iff_eq_starProjection.mp hQ.one_sub
  exact (congrArg norm hv).le.trans V.starProjection_norm_le

theorem comp_bdd (D : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) {R : ℝ} (hD : ‖D‖≤R) (hP : ‖P‖≤1) :
    ‖D.comp P‖≤R :=
  (D.opNorm_comp_le P).trans ((mul_le_of_le_one_right (norm_nonneg D) hP).trans hD)

theorem comp_rank_le (D : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) : rankN (D.comp P)≤rankN D := by
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range P.toLinearMap D.toLinearMap)

theorem diff_comp (D : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (Q P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) :
    D.comp P-(D.comp (1-Q)).comp P=D.comp (Q.comp P) := by
  apply ContinuousLinearMap.ext
  intro x
  change D (P x)-D (P x-Q (P x))=D (Q (P x))
  rw [map_sub];abel

set_option maxHeartbeats 450000 in
theorem uniform_test_small (l : ℕ) {R : ℝ} (hR : 0≤R) :
    ∃ C : ℝ,0<C ∧ ∀ D : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J,‖D‖≤R →
      ∀ Q : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I,IsStarProjection Q → rankN (D.comp (1-Q))≤l →
      ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∀ t : ℝ,0≤t→ ‖Q.comp U.starProjection‖≤t →
        |opTest l (D.comp U.starProjection)|≤C*t := by
  obtain ⟨L,hL,H⟩ := opTest_lipschitz (I:=I) (J:=J) l R
  refine ⟨L*R+1,by positivity,?_⟩
  intro D hD Q hQ hRank U t ht hT
  let P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I := U.starProjection
  let F : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J := D.comp (1-Q)
  have hn : ‖F‖≤R := comp_bdd D (1-Q) hD (complement_norm_le Q hQ)
  have hLow : opTest l (F.comp P)=0 := (opTest_zero_iff l (F.comp P)).mpr ((comp_rank_le F P).trans hRank)
  have hbd := H (D.comp P) (F.comp P) (comp_bdd D P hD U.starProjection_norm_le) (comp_bdd F P hn U.starProjection_norm_le)
  rw [hLow,sub_zero] at hbd
  have herr : ‖D.comp P-F.comp P‖≤R*t := by
    rw [show D.comp P-F.comp P=D.comp (Q.comp P) from diff_comp D Q P]
    exact (D.opNorm_comp_le (Q.comp P)).trans (mul_le_mul hD hT (norm_nonneg _) hR)
  apply hbd.trans ((mul_le_mul_of_nonneg_left herr hL).trans ?_)
  rw [add_mul,one_mul,mul_assoc];exact le_add_of_nonneg_right ht
end MultiplicativeConvolutions.TubeRankStability
