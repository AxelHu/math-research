import ReflectedPins.Reflections

/-! A terminal estimate with the charge coefficient left as a parameter for the integer refinement. -/

noncomputable section
open Set Filter
open scoped Classical

namespace ReflectedPins


def critical (d s t c : ℝ) := 2*s-d-1+c*(s+t-d)

/-- Remaining information inputs for the unobserved radial clock. -/
structure Endpoint (p q s t : ℝ) (X B M : ℝ → ℝ) : Prop where
  origin : X 0 = 0
  joint_zero : B 0 = 0
  budget : MonotoneOn (fun u => p*u+2*M u-X u-B u) clock
  source : s-1 ≤ X 1
  pins : t ≤ B 1
  outgoing : ∀ u ∈ clock, q*(1-u) ≤ B 1-B u

namespace Endpoint

variable {p q s t c : ℝ} {X B M : ℝ → ℝ} (T : Endpoint p q s t X B M)
include T

theorem amount (C : Counter M) : s+t-(p+1) ≤ 2*M 1 := by
  have h := T.budget ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  dsimp only at h
  rw [T.origin,T.joint_zero,C.zero] at h
  linarith only [h,T.source,T.pins]

theorem tail (C : Counter M) {b : ℝ} (hb : IsGreatest (active M) b) :
    X 1-X (2*b) ≤ (p-q)*(1-2*b) := by
  have hh : 2*b ∈ clock :=
    ⟨by linarith only [hb.1.1.1],by linarith only [C.half hb.1]⟩
  have h := T.budget hh ⟨zero_le_one,le_rfl⟩ hh.2
  dsimp only at h
  rw [C.halted hb] at h
  linarith only [h,T.outgoing _ hh]

theorem telescope (C : Counter M) {b : ℝ} (hb : IsGreatest (active M) b)
    (hc : 0 ≤ c) (hz : c*M b ≤ Z p X b) :
    critical (p+1) s t c+2*rate p q*(1/2-b) ≤ 0 := by
  rw [C.finish hb] at hz
  unfold Z at hz
  unfold critical rate
  linarith only [T.source,T.tail C hb,hz,mul_le_mul_of_nonneg_left (T.amount C) hc]

theorem bound (C : Counter M) (ht : p/2 ≤ t) (hq : 0 ≤ rate p q)
    (hc : 0 ≤ c) (hz : ∀ b ∈ active M, c*M b ≤ Z p X b) :
    critical (p+1) s t c ≤ 0 := by
  by_cases hp : 0 < M 1
  · obtain ⟨b,hb⟩ := (active_compact M).exists_isGreatest (C.nonempty hp)
    have hw := mul_nonneg hq (sub_nonneg.mpr (C.half hb.1))
    linarith only [hw,T.telescope C hb hc (hz b hb.1)]
  · have h : s+t-(p+1) ≤ 0 := by linarith only [T.amount C,le_of_not_gt hp]
    unfold critical
    linarith only [h,ht,mul_nonpos_of_nonneg_of_nonpos hc h]

end Endpoint

theorem baseline {p q s t : ℝ} {X A B M : ℝ → ℝ}
    (R : Reflection p q X A M) (T : Endpoint p q s t X B M)
    (ht : p/2 ≤ t) (hq : 0 ≤ rate p q) :
    critical (p+1) s t (2*q-p) ≤ 0 :=
  T.bound R.count ht hq hq (fun _ hu => R.charge hq hu)

end ReflectedPins
