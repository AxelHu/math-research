import PeakCoeff.Link.WordLaw

/-! The same period that returns every label gives a central power.
For its action on the kernel this follows directly by evaluating the
return at the identity and then at each kernel member. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge PeakFlat.DiscreteClockWords PeakFlat.ClockFrequencyOrbit
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : PeakSystem I V}
  (P : Presentation T G)

theorem rot_power (i : I) (m : ℕ) (k : K P.C.time) :
    ((P.rot i^m) k).val=(P.step^(m*P.duration i))⁻¹*k.val*P.gen i^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change P.step^(-(P.duration i:ℤ))*((P.rot i^m) k).val*P.gen i=_
    rw [zpow_neg,zpow_natCast,ih,Nat.succ_mul,pow_add,mul_inv_rev,pow_succ]
    simp only [mul_assoc]

variable [Fintype (K P.C.time)]

theorem return_eq (i : I) (k : K P.C.time) :
    P.step^(period P.duration P.rot i)*k.val = k.val*P.gen i^(orderOf (P.rot i)) := by
  have h := P.rot_power i (orderOf (P.rot i)) k
  rw [pow_orderOf_eq_one,Equiv.Perm.one_apply, mul_assoc] at h
  rw [period,anchorWord,repeat_duration]
  exact (eq_inv_mul_iff_mul_eq.mp h)

theorem return_power (i : I) :
    P.gen i^(orderOf (P.rot i)) = P.step^(period P.duration P.rot i) := by
  simpa only [initial,mul_one,one_mul] using (P.return_eq i P.initial).symm

theorem return_kernel (i : I) (k : K P.C.time) :
    Commute (P.step^(period P.duration P.rot i)) k.val := by
  have h := P.return_eq i k
  rw [P.return_power] at h
  exact h

theorem central (i : I) (g : G) : Commute (P.step^(period P.duration P.rot i)) g := by
  let m := P.C.time g
  let k : K P.C.time := ⟨(P.step^m)⁻¹*g,by
    rw [P.C.time_mul,P.C.time_inv,P.time_zpow]
    exact neg_add_cancel _⟩
  have h : g=P.step^m*k.val := (mul_inv_cancel_left _ _).symm
  rw [h]
  exact (((Commute.refl P.step).pow_left _).zpow_right m).mul_right (P.return_kernel i k)

theorem freq_return (v : peakSpace T) (i : I) (k : K P.C.time) (n : ℤ) :
    P.act (P.step^(period P.duration P.rot i)) (P.freq v (n+period P.duration P.rot i) k) =
      P.freq v n k := by
  let L := period P.duration P.rot i
  change P.act (P.step^L) (P.act (P.step^(-(n+L))*k.val) v) = P.act (P.step^(-n)*k.val) v
  rw [← P.act_mul,mul_assoc,(P.return_kernel i k).symm.eq,← mul_assoc,
    ← zpow_natCast,← zpow_add,show -(n+L)+(L:ℤ) = -n by ring]

end PeakLink.Presentation
