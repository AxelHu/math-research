import TangentChains.ContactPoint
import TangentChains.MovingSupport
import TangentChains.ContactCriterion
import TangentChains.MarkedRigidity

/-! A linear image containing exactly the nonmarked directions of
the nested ball body. No regularity of the fibers is imposed. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {K : Set E} {s : E →ₗ[ℝ] ℝ} {Y : Fin n → E →ₗ[ℝ] ℝ} {R : E → ℝ}

structure Projection (K : Set E) (s : E →ₗ[ℝ] ℝ) (Y : Fin n → E →ₗ[ℝ] ℝ) : Prop where
  nonneg : ∀ p ∈ K, 0 ≤ s p
  zero : ∀ p ∈ K, s p = 0 → ∀ i, Y i p = 0
  image : ∀ p ∈ K, 0 < s p → ∃ z ∈ body n, z ≠ mark ∧ ∀ i, Y i p = s p * z i
  reach : ∀ z ∈ body n, z ≠ mark → ∃ p ∈ K, 0 < s p ∧ ∀ i, Y i p = s p * z i

def cut (s : E →ₗ[ℝ] ℝ) (Y : Fin n → E →ₗ[ℝ] ℝ) (i : Fin n) : E →ₗ[ℝ] ℝ :=
  if i.val = 0 then Y i else s - Y i

def surface (s : E →ₗ[ℝ] ℝ) (Y : Fin n → E →ₗ[ℝ] ℝ) (t : ℝ) : E →ₗ[ℝ] ℝ :=
  height n t • s - ∑ i, normal t i • Y i

theorem cut_eval {p : E} {z : Vec n} (he : ∀ i, Y i p = s p * z i) (i : Fin n) :
    cut s Y i p = s p * form i 1 z := by
  unfold cut form
  by_cases hi : i.val = 0
  · rw [if_pos hi,if_pos hi,he]
  rw [if_neg hi,if_neg hi,LinearMap.sub_apply,he]
  ring

theorem surface_eval (t : ℝ) (p : E) :
    surface s Y t p = height n t * s p - pairing (normal t) (fun i => Y i p) := by
  simp only [surface,pairing,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

theorem surface_scaled (t : ℝ) {p : E} {z : Vec n} (he : ∀ i, Y i p = s p * z i) :
    surface s Y t p = s p * (height n t - pairing (normal t) z) := by
  rw [surface_eval,mul_sub,mul_comm (s p) (height n t),pairing,pairing,Finset.mul_sum]
  refine congrArg (_ - ·) (Finset.sum_congr rfl ?_)
  intro i _
  rw [he]
  ring

theorem surface_base (hn : 2 ≤ n) (k : Fin n) (hk : k.val + 1 = n) (p : E) :
    surface s Y 0 p = cut s Y k p := by
  rw [surface_eval,base_height hn k hk,base_normal k hk,row_pair,orientation,cut,
    if_neg (show k.val ≠ 0 by omega),if_neg (show k.val ≠ 0 by omega),
    LinearMap.sub_apply,one_mul,one_mul]

theorem surface_continuous (s : E →ₗ[ℝ] ℝ) (Y : Fin n → E →ₗ[ℝ] ℝ) (p : E) :
    Continuous (fun t => surface s Y t p) := by
  simp only [surface_eval]
  exact ((height_continuous _).mul continuous_const).sub (pairing_continuous _)

theorem Projection.zero_set (h : Projection K s Y) (hm : MaximumOn K (cut s Y) R)
    {p : E} (hp : p ∈ K) : 0 ≤ R p ∧ (R p = 0 ↔ s p = 0) := by
  rcases (h.nonneg p hp).eq_or_lt with hz|hz
  · obtain ⟨i,hi⟩ := (hm p hp).2
    have hi' : cut s Y i p = 0 := by
      unfold cut
      split
      · exact h.zero p hp hz.symm i
      rw [LinearMap.sub_apply,h.zero p hp hz.symm i,← hz,sub_zero]
    have hr := hi.symm.trans hi'
    exact ⟨hr.ge,iff_of_true hr hz.symm⟩
  obtain ⟨z,hz',hne,he⟩ := h.image p hp hz
  obtain ⟨i,hi⟩ := some_positive hz' hne
  have hpos := (hm p hp).1 i
  rw [cut_eval he] at hpos
  have ht := (mul_pos hz hi).trans_le hpos
  exact ⟨ht.le,iff_of_false ht.ne' hz.ne'⟩

theorem Projection.surface_face (h : Projection K s Y) (hm : MaximumOn K (cut s Y) R)
    (t : ℝ) (ht : 0 ≤ t) (hb : t < 1/2) : surface s Y t ∈ DualFace K R := by
  intro p hp
  rcases (h.nonneg p hp).eq_or_lt with hz|hz
  · have he : surface s Y t p = 0 := by
      simp only [surface_eval,pairing,h.zero p hp hz.symm,← hz,mul_zero,Finset.sum_const_zero,
        sub_zero]
    exact ⟨he.ge,fun _ => he⟩
  obtain ⟨z,hz',_,he⟩ := h.image p hp hz
  rw [surface_scaled t he]
  exact ⟨mul_nonneg hz.le (sub_nonneg.mpr (supporting ht hb hz')),
    fun hr => (hz.ne' ((h.zero_set hm hp).2.mp hr)).elim⟩

end TangentChains.Marked
