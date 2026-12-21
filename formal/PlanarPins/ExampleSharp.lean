import PlanarPins.ExampleCharge
import PlanarPins.Tolerance

/-! The scalar constraints force the order η(2t−1) of the available shortfall near t = 1/2. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


namespace Example
variable {t u η : ℝ}

/-- Numerical examples only. No realization by an incidence configuration
or by the finite tilted laws is asserted. -/
theorem obstruction (R : Range t u) :
    ∃ f g X, Profile 2 t f ∧ Profile 2 (source t-bend t*u) g ∧ Profile 2 0 X ∧
      g 1 = source t-bend t*u ∧ Distance g X ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 2*b ≤ 1+a →
        X (1-a)-X (1-b)+L f 1 a b ≤ b-a) ∧
      u/4 ≤ pinFloor t u-f u ∧
      rho t*u = sourceFloor t (1-u)-g (1-u) ∧
      rho t*u = spatial t (1-u)-X (1-u) := by
  refine ⟨pin t u,mass t u,space t u,R.kappa,R.original,R.conditional,R.value,
    Range.distance t u,fun _ _ => R.costs,?_⟩
  have hx : rho t ≤ 1-u := by unfold rho; linarith only [R.finish,R.above]
  have hh : spatial t (1-u)-space t u (1-u) = rho t*u := by
    rw [spatial,min_eq_right hx,space,sub_sub_cancel,R.pay_left le_rfl]
    unfold rho endPay bend stop
    ring
  have hw : 0 ≤ bend t := by unfold bend stop; linarith only [R.above]
  have h : u ≤ pinFloor t u :=
    le_min (by linarith only [R.start])
      (le_min (by linarith only [hw]) (R.finish.trans R.above))
  refine ⟨?_,?_,hh.symm⟩
  · rw [R.pin_left le_rfl]
    linarith only [h,mul_le_mul_of_nonneg_right R.below R.start]
  · rw [source_decomposition,mass]
    linarith only [hh]

/-- At one half the endpoint shortfall is zero. The two asserted lower
envelopes still fail by at least 1/8 at the middle depth. -/
theorem half_fails :
    ∃ f g X, Profile 2 (1/2) f ∧ Profile 2 (source (1/2)) g ∧ Profile 2 0 X ∧
      g 1 = source (1/2) ∧ Distance g X ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 2*b ≤ 1+a →
        X (1-a)-X (1-b)+L f 1 a b ≤ b-a) ∧
      1/8 ≤ pinFloor (1/2) (1/2)-f (1/2) ∧
      1/4 = sourceFloor (1/2) (1/2)-g (1/2) ∧
      1/4 = spatial (1/2) (1/2)-X (1/2) := by
  have hw : bend (1/2) = 0 := by norm_num [bend,stop]
  have hr : rho (1/2) = 1/2 := by norm_num [rho]
  have h := obstruction (t:=1/2) (u:=1/2) ⟨le_rfl,by norm_num,by norm_num,le_rfl⟩
  rw [hw,zero_mul,sub_zero,hr] at h
  norm_num at h ⊢
  exact h

theorem necessary (R : Range t u) (ht : 1/2 < t)
    (test : ∀ f g X, Steps t f X → Profile 2 (source t-bend t*u) g →
      Distance g X → CloseShape t η f g X) :
    bend t*u ≤ 4*η*bend t := by
  obtain ⟨f,g,X,F,G,Y,_,D,C,h,_⟩ := obstruction R
  have S : Steps t f X := ⟨ht,by linarith only [R.upper],F,Y,fun _ _ ha hab hb hr =>
    C _ _ ha hab.le hb hr.le⟩
  have hk := (test f g X S G D).pin u ⟨R.start,R.end_le⟩
  have hw : 0 ≤ bend t := by unfold bend stop; linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right (by linarith only [h,hk] : u ≤ 4*η) hw]

end Example

end PlanarPins
