import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Group

/-! Positive products which are relatively separated in operator norm
have common multiples. We do not assume the signed group is discrete. -/

noncomputable section
namespace PeakBridge

structure ScaledAction (G V : Type*) [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  rep : G →* (V →L[ℝ] V)
  scale : G →* ℝ
  pos : ∀ g, 0 < scale g
  bound : ∀ g, ‖rep g‖ ≤ scale g

namespace ScaledAction
open Metric Set

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (A : ScaledAction G V)

def Near (B : ℝ) (g h : G) := B*‖A.rep g - A.rep h‖ < A.scale g

theorem near_symm {B : ℝ} {g h : G} (he : A.scale g = A.scale h)
    (hgh : A.Near B g h) : A.Near B h g := by
  unfold Near at *
  rw [norm_sub_rev,← he]
  exact hgh

theorem near_left {B : ℝ} (hB : 0 < B) {g h : G} (hgh : A.Near B g h)
    (k : G) : A.Near B (k*g) (k*h) := by
  unfold Near at *
  rw [map_mul,map_mul,← mul_sub,map_mul]
  have h := (norm_mul_le (A.rep k) (A.rep g-A.rep h)).trans
    (mul_le_mul_of_nonneg_right (A.bound k) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h hB.le).trans_lt ?_
  rw [mul_left_comm B]
  exact mul_lt_mul_of_pos_left hgh (A.pos _)

theorem near_right {B : ℝ} (hB : 0 < B) {g h : G} (hgh : A.Near B g h)
    (k : G) : A.Near B (g*k) (h*k) := by
  unfold Near at *
  rw [map_mul,map_mul,← sub_mul,map_mul]
  have h := (norm_mul_le (A.rep g-A.rep h) (A.rep k)).trans
    (mul_le_mul_of_nonneg_left (A.bound k) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h hB.le).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hgh (A.pos _)

theorem near_of_infinite [FiniteDimensional ℝ V] {ι : Type*} [Infinite ι]
    {B a b : ℝ} (hB : 0 < B) (ha : 0 < a)
    (g : ι → G) (hg : ∀ i, a ≤ A.scale (g i) ∧ A.scale (g i) ≤ b) :
    ∃ i j, i ≠ j ∧ A.Near B (g i) (g j) := by
  haveI := FiniteDimensional.proper ℝ (V →L[ℝ] V)
  obtain ⟨s,_,hs,hcover⟩ := (isCompact_closedBall (0 : V →L[ℝ] V) b).finite_cover_balls
    (show 0 < a/B/2 by positivity)
  have hc (i : ι) : ∃ u : s, dist (A.rep (g i)) u.val < a/B/2 := by
    have h := hcover (mem_closedBall_zero_iff.mpr ((A.bound (g i)).trans (hg i).2))
    obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨hu',h'⟩ := mem_iUnion.mp hu
    exact ⟨⟨u,hu'⟩,h'⟩
  choose u hu using hc
  haveI := hs.to_subtype
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite u
  refine ⟨i,j,hij,?_⟩
  have h : dist (A.rep (g i)) (A.rep (g j)) < a/B := by
    have hi := hu i
    rw [he] at hi
    have ht := dist_triangle_right (A.rep (g i)) (A.rep (g j)) (u j).val
    linarith only [ht,hi,hu j]
  rw [dist_eq_norm] at h
  exact ((lt_div_iff₀' hB).mp h).trans_le (hg i).1

theorem powers_meet [FiniteDimensional ℝ V] (S : Submonoid G)
    {B : ℝ} (hB : 0 < B) (hsep : ∀ g ∈ S, ∀ h ∈ S, A.Near B g h → g=h)
    (g h : G) (hg : g ∈ S) (hh : h ∈ S) (he : A.scale g = A.scale h) :
    ∃ k : ℕ, 0 < k ∧ g^k=h^k := by
  let f (n : ℕ) := g^n*(h^n)⁻¹
  have heq (n : ℕ) : A.scale (f n)=1 := by
    have hc : f n*h^n=g^n := by unfold f; group
    apply mul_right_cancel₀ (A.pos (h^n)).ne'
    rw [one_mul,← map_mul,hc,map_pow,map_pow,he]
  obtain ⟨i,j,hij,hnear⟩ := A.near_of_infinite hB (b:=1) one_pos f
    (fun i => ⟨(heq i).ge,(heq i).le⟩)
  have he' : ∃ m n : ℕ, m<n ∧ A.Near B (f m) (f n) := by
    rcases lt_or_gt_of_ne hij with hlt|hgt
    · exact ⟨i,j,hlt,hnear⟩
    · exact ⟨j,i,hgt,A.near_symm ((heq i).trans (heq j).symm) hnear⟩
  obtain ⟨m,n,hmn,hn⟩ := he'
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hmn.le
  subst n
  have hne := A.near_right hB (A.near_left hB hn (g^m)⁻¹) (h^(m+k))
  have h₁ : (g^m)⁻¹ * f m * h^(m+k) = h^k := by
    unfold f
    rw [pow_add h]
    group
  have h₂ : (g^m)⁻¹ * f (m+k) * h^(m+k) = g^k := by
    unfold f
    rw [pow_add g]
    group
  rw [h₁,h₂] at hne
  exact ⟨k,by omega,(hsep _ (S.pow_mem hh k) _ (S.pow_mem hg k) hne).symm⟩

end ScaledAction
end PeakBridge
