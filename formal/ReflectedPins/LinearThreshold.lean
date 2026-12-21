import ReflectedPins.LinearEndpoint
import ReflectedPins.IntegerBarrier

/-! Uniform linear threshold, including independent losses in all three exponents. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


open Shear
variable {p : ℕ} {q s t : ℝ}

theorem Ready.linear_threshold (P : Ready p q s t)
    (hp : 0 ≤ rate p q) (hq : 0 < q) (ht : (p:ℝ)/2 ≤ t) :
    critical (p+1) s t (3*q/16) ≤ 0 := by
  by_contra! h
  let F := Rows.Joint.linearFactor q
  have hF : 0 < F := by unfold F Rows.Joint.linearFactor; positivity
  let w := critical (p+1) s t (3*q/16)/(2*F)
  have hw : 0 < w := div_pos h (by positivity)
  obtain ⟨A⟩ := tuning p hw
  obtain ⟨n,E,R,hE,hi,⟨J⟩⟩ := P A.δ A.small
  have he := J.finite_linear A hw hE ht hq hp hi
  have hn := (A.control R.size hE).1
  have hh : critical (p+1) s t (3*q/16) ≤ F*w :=
    le_of_mul_le_mul_right (by rw [mul_assoc];exact he) hn
  have h₀ : w*(2*F) = critical (p+1) s t (3*q/16) := div_mul_cancel₀ _ (by positivity)
  linarith only [h₀,hh,h]

theorem Nearby.linear_threshold (P : Nearby p q s t) (ht : (p:ℝ)/2 < t)
    (hp : 0 < rate p q) :
    critical (p+1) s t (3*q/16) ≤ 0 := by
  by_contra! h
  have hq : 0 < q := by unfold rate at hp;linarith only [hp,Nat.cast_nonneg (α:=ℝ) p]
  let D := 2+3/16*(|s+t-(p+1)|+2*q)
  have hd : 0 < D := by unfold D; positivity
  let ε := min (t-p/2) (min (rate p q/4) (critical (p+1) s t (3*q/16)/(2*D)))
  have he : 0 < ε := lt_min (sub_pos.mpr ht) (lt_min (by positivity) (div_pos h (by positivity)))
  have h₀ : ε ≤ t-p/2 := min_le_left _ _
  have h₁ : ε ≤ rate p q/4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ critical (p+1) s t (3*q/16)/(2*D) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨q',s',t',hq',hs',ht',P'⟩ := P ε he
  have hp' : 0 < rate p (q-ε) := by unfold rate at *;linarith only [hp,h₁]
  have hq'₀ : 0 < q-ε := by
    unfold rate at hp'
    linarith only [hp',Nat.cast_nonneg (α:=ℝ) p]
  have hz := (P'.weaken hq'₀.le hq' hs' ht').ready.linear_threshold hp'.le hq'₀
    (by linarith only [h₀])
  have hx := (le_div_iff₀ (by positivity : 0 < 2*D)).mp h₂
  have hv := mul_le_mul_of_nonneg_right (le_abs_self (s+t-(p+1))) he.le
  unfold critical D at *
  linarith only [h,hx,hv,hz,sq_nonneg ε]

theorem Nearby.linear_excluded (h : (p:ℝ)/2 < min s (min t (p:ℝ)))
    (hs : 0 < critical (p+1) s t (3*min s (min t (p:ℝ))/16)) :
    ¬ Nearby p (min s (min t (p:ℝ))) s t := by
  intro H
  exact hs.not_ge (H.linear_threshold (lt_min_iff.mp (lt_min_iff.mp h).2).1
    (by unfold rate;linarith only [h]))

end ReflectedPins
