import ConditionalPowers.PinProductSlabs
import Mathlib.Tactic
noncomputable section
open Set Metric Real MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalPulledCone
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def affine (v:X) (a:ℝ) (C:X→L[ℝ]X) (x:X):X:=v+a • C x
/-- Lower singular bound of every realized normalized frame passes to the dual, with the same quantitative constant. -/
theorem dual {C:X→L[ℝ]X} {H:ℝ} (hp:0<H) (onto:Function.Surjective C)
    (lower:∀ x,‖x‖≤H*‖C x‖) {L:X→L[ℝ]ℝ} (nL:‖L‖=1) : H⁻¹≤‖L.comp C‖:=by
  have m:‖L‖≤‖L.comp C‖*H:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hp.le)
    intro y
    obtain ⟨x,rfl⟩:=onto y
    calc
      ‖L (C x)‖≤‖L.comp C‖*‖x‖:=(L.comp C).le_opNorm x
      _ ≤ ‖L.comp C‖*(H*‖C x‖):=mul_le_mul_of_nonneg_left (lower x) (norm_nonneg _)
      _ = _ :=by ring
  rw [nL] at m;simpa [one_div] using (div_le_iff₀ hp).mpr m
/-- Two points are normalized in the same actual cylinder. The radius in the address coordinates is independent of its depth. -/
theorem cylinder {K:Set X} {δ ε R H a:ℝ} (hp:0<H) (he:0<ε) (hr:0<R) (ha:0<a)
    (small:a*(2*R)<δ) (thin:∀ x∈K,∃ L:X→L[ℝ]ℝ,‖L‖=1 ∧ ∀ y∈K,dist y x<δ→ |L (y-x)|≤ε*dist y x)
    (v:X) (C:X→L[ℝ]X) (normC:‖C‖≤1) (onto:Function.Surjective C) (lower:∀ x,‖x‖≤H*‖C x‖)
    (live:((affine v a C ⁻¹' K) ∩ closedBall 0 R).Nonempty):
    ∃ P:X→L[ℝ]ℝ,‖P‖=1 ∧ ∃ c:ℝ,(affine v a C ⁻¹' K)∩closedBall 0 R ⊆ {x| |P x-c|≤ε*(2*R)*H}:=by
  obtain ⟨z,hz,hRz⟩:=live
  obtain ⟨L,nL,tan⟩:=thin _ hz
  let A:=L.comp C
  obtain ⟨P,nP,c,sub⟩:=PinSlab.normalize (L:=A) (inv_pos.mpr hp) (dual hp onto lower nL)
    (mul_pos he (by positivity : 0<2*R)) (A z)
  refine ⟨P,nP,c,?_⟩
  rintro x ⟨hx,hRx⟩
  have uz:‖z‖≤R:=by simpa using hRz
  have ux:‖x‖≤R:=by simpa using hRx
  have diam:‖C (x-z)‖≤2*R:=calc
    ‖C (x-z)‖ ≤ ‖C‖*‖x-z‖:=C.le_opNorm _
    _ ≤ 1*‖x-z‖:=mul_le_mul_of_nonneg_right normC (norm_nonneg _)
    _ ≤ 2*R:=by have h:=norm_sub_le x z; linarith
  have diff: affine v a C x-affine v a C z=a • C (x-z):=by
    simp [affine,map_sub,smul_sub]
  have dis:dist (affine v a C x) (affine v a C z)=a*‖C (x-z)‖:=by rw [dist_eq_norm,diff,norm_smul_of_nonneg ha.le]
  have bnd:=tan _ hx (dis.trans_lt ((mul_le_mul_of_nonneg_left diam ha.le).trans_lt small))
  rw [diff,map_smul,smul_eq_mul,abs_mul,abs_of_pos ha,dis] at bnd
  have abs:|A x-A z|≤ε*(2*R):=by
    rw [←map_sub];change |L (C (x-z))|≤_
    exact (le_of_mul_le_mul_left (by simpa only [mul_left_comm a ε,mul_assoc] using bnd : a*|L (C (x-z))|≤a*(ε*‖C (x-z)‖)) ha).trans (mul_le_mul_of_nonneg_left diam he.le)
  have h:=sub (show x∈PinSlab.slab A (A z) (ε*(2*R)) from abs)
  simpa [PinSlab.slab,div_eq_mul_inv] using h
#print axioms dual
#print axioms cylinder
end ConditionalPowers.OriginalPulledCone
