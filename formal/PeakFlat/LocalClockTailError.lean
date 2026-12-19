import PeakFlat.ClockPathClipping
import PeakFlat.ReadingsFromClippedPaths
import PeakFlat.IntegerPhaseTails
import PeakFlat.SynchronousClockPaths

/-! Removing ticks outside one central clock window introduces only
a two-sided geometric error, uniform over every finite history.
Synchronizing m independent paths multiplies this error by m. -/
noncomputable section
namespace PeakFlat.LocalClockTailError
open Finset
open PeakFlat.ClockPathClipping PeakFlat.ReadingsFromClippedPaths PeakFlat.IntegerPhaseTails
  PeakFlat.SynchronousClockPaths PeakFlat.FiniteClockPaths
variable {S E : Type*}

def stride (r : ℕ) := 4*r+3

def center (r j : ℕ) := j*stride r+2*r+1

theorem center_outside (r j t : ℕ) (h : t∉Set.Ico (j*stride r) ((j+1)*stride r)) :
    2*r+2≤((t:ℤ)-(center r j:ℤ)).natAbs := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  have hA : t<j*stride r ∨ (j+1)*stride r≤t := by
    by_contra! H
    exact h ⟨H.1,H.2⟩
  have hc : center r j=j*stride r+(2*r+1) := by unfold center; omega
  have he : (j+1)*stride r=j*stride r+(4*r+3) := by rw [Nat.succ_mul]; rfl
  rw [hc]
  push_cast at *
  rcases hA with hL|hR
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

theorem clipped_joint_path_error (next : S→E→S) (a : ℤ→S→E→ℂ)
    (ha : ∀ i s e,‖a i s e‖=1)
    {C q : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1)
    (hA : ∀ i s e,‖a i s e-1‖≤C*q^i.natAbs)
    (r m j N : ℕ) (s : Fin m→S) (w : Fin N→Fin m→E) :
    let L (j t : ℕ) := jointL (fun v=>a ((center r j:ℤ)-v)) t
    ‖pathProduct (jointNext next) (L j) 0 N s w-
      pathProduct (jointNext next) (clip (stride r) L j) 0 N s w‖≤
      (m:ℝ)*C*(2*(q^(2*r+2)/(1-q))) := by
  intro L
  classical
  have hL (t : ℕ) (u : Fin m→S) (e : Fin m→E) : ‖L j t u e‖=1 :=
    jointL_norm _ (fun i x g=>ha _ _ _) _ _ _
  have hClip (t : ℕ) (u : Fin m→S) (e : Fin m→E) : ‖clip (stride r) L j t u e‖=1 := by
    unfold clip
    split <;> simp only [hL,norm_one]
  let err (t : ℕ) := if t∈Set.Ico (j*stride r) ((j+1)*stride r) then 0
    else (m:ℝ)*C*q^((t:ℤ)-(center r j:ℤ)).natAbs
  have hE (t : ℕ) (u : Fin m→S) (e : Fin m→E) : ‖L j t u e-clip (stride r) L j t u e‖≤err t := by
    unfold clip err
    split
    · simp only [sub_self,norm_zero,le_refl]
    · have H := norm_finset_prod_sub_prod_le (Finset.univ : Finset (Fin m))
        (fun x=>a ((center r j:ℤ)-t) (u x) (e x)) (fun _=>1)
        (fun x _=>(ha _ (u x) (e x)).le) (fun _ _=>by simp only [norm_one,le_refl])
      change ‖(∏ x,a ((center r j:ℤ)-t) (u x) (e x))-1‖≤_
      rw [Finset.prod_const_one] at H
      refine H.trans ?_
      have e' : (((center r j:ℤ)-t).natAbs)=((t:ℤ)-(center r j:ℤ)).natAbs := by
        rw [←Int.natAbs_neg,neg_sub]
      have H' := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin m))) (fun x _=>hA ((center r j:ℤ)-t) (u x) (e x))
      rw [e',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at H'
      exact H'
  have H := norm_pathProduct_sub_pathProduct_le (jointNext next) (L j) (clip (stride r) L j)
    hL hClip err hE 0 N s w
  simp only [Nat.zero_add] at H
  refine H.trans ?_
  let S := (range N).image (fun t : ℕ=>(t:ℤ))
  let U := S.filter (fun t=>t.toNat∉Set.Ico (j*stride r) ((j+1)*stride r))
  have Hsum : (∑ i∈range N,err i)=(m:ℝ)*C*(∑ t∈U,q^(t-(center r j:ℤ)).natAbs) := by
    rw [Finset.mul_sum]
    simp only [U,S]
    have hInj : Set.InjOn (fun t : ℕ=>(t:ℤ)) (range N : Set ℕ) := Int.ofNat_injective.injOn
    rw [sum_filter,sum_image hInj]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    by_cases h : i∈Set.Ico (j*stride r) ((j+1)*stride r)
    · simp only [err,Int.toNat_natCast,if_pos h,if_neg (not_not_intro h)]
    · simp only [err,Int.toNat_natCast,if_neg h,if_pos h]
  rw [Hsum]
  refine mul_le_mul_of_nonneg_left (two_sided_geometric_tail U q hq hq₁ (center r j) (2*r+2) ?_)
    (mul_nonneg (by positivity) hC)
  intro t ht
  obtain ⟨htS,htN⟩ := Finset.mem_filter.mp ht
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp htS
  exact center_outside r j k (by simpa only [Int.toNat_natCast] using htN)

#print axioms clipped_joint_path_error
end PeakFlat.LocalClockTailError
