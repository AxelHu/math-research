import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Conditional centers of a finite terminal law stay within the
same prefix uncertainty region. All discarded-path tests are
made separately from this conditional expectation. -/
noncomputable section
namespace ConditionalPowers.ConditionalCenters
open Finset
open scoped RealInnerProductSpace
variable {V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I] [Fintype J]

theorem barycenter_ball (p : I→ℝ) (Z : I→V) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1)
    (c : V) (r : ℝ) (hZ : ∀ i,p i≠0→‖Z i-c‖≤r) :
    ‖(∑ i,p i • Z i)-c‖≤r := by
  have e : (∑ i,p i • Z i)-c=∑ i,p i • (Z i-c) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [e]
  calc
    _ ≤ ∑ i,‖p i • (Z i-c)‖ := norm_sum_le _ _
    _ ≤ ∑ i,p i*r := Finset.sum_le_sum fun i _=>by
      by_cases hi : p i=0
      · simp [hi]
      · rw [norm_smul_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (hZ i hi) (hp i)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

theorem child_mean_displacement (p : I→ℝ) (q : I→J→ℝ) (Z : I→J→V)
    (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) (hq : ∀ i j,0≤q i j)
    (hq1 : ∀ i,∑ j,q i j=1)
    (c : V) (r : ℝ)
    (hZ : ∀ i j,p i≠0 → q i j≠0 → ‖Z i j-c‖≤r)
    (i : I) (hi : p i≠0) :
    ‖(∑ j,q i j • Z i j)-(∑ k,p k • (∑ j,q k j • Z k j))‖≤2*r := by
  let m (k : I) := ∑ j,q k j • Z k j
  have hm (k : I) (hk : p k≠0) : ‖m k-c‖≤r :=
    barycenter_ball (q k) (Z k) (hq k) (hq1 k) c r (fun j hj=>hZ k j hk hj)
  have hParent := barycenter_ball p m hp h1 c r hm
  have he : m i-(∑ k,p k • m k) = (m i-c)+(-(∑ k,p k • m k-c)) := by abel
  change ‖m i- (∑ k,p k • m k)‖≤_
  rw [he]
  exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [hm i hi,hParent])

theorem projected_child_mean_centered (p : J→ℝ) (Z : J→V) (h1 : ∑ j,p j=1) (ξ : V) :
    let m := ∑ j,p j • Z j
    (∑ j,p j*(⟪ξ,Z j⟫-⟪ξ,m⟫))=0 := by
  dsimp only
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul]
  simp only [inner_sum,real_inner_smul_right,sub_self]

end ConditionalPowers.ConditionalCenters
