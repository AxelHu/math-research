import LocalPollard.DriftCost

/-! A first-order loss at a fixed interior triple on reciprocal meshes. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

open Arc Drift

variable {h : ℝ} {n : ℕ}

/-- The incomplete period is entirely inside both inputs. It contributes to
their masses but never to the numerator of the cost. -/
theorem drift_attain (hh : 0 < h) (he : (n : ℝ)*h = 1) :
    ∃ P T : ℝ → ℝ, Band P ∧ Profile T ∧ mass P = 2/5 ∧ Tested T h (2/5) ∧
      triple P P T = (1/5 - (1/10)/((n : ℝ)+1/10))^2 / 4 := by
  have hn : 1 ≤ (n : ℝ) := by
    have hp : 0 < n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he)
    exact_mod_cast hp
  have hh1 : h ≤ 1 := by linarith only [he,mul_le_mul_of_nonneg_right hn hh.le]
  let k : ℝ := n + 1/10
  let p := 2/5 - 3*h/50
  let a := 2/5 + h/25
  let u := (p-1/10)/2
  let t := endpoint p p a
  have hk : 0 < k := by unfold k; positivity
  have hp : p ∈ Icc (0 : ℝ) 1 := by unfold p; constructor <;> linarith
  have ha : a ∈ Icc (0 : ℝ) 1 := by unfold a; constructor <;> linarith
  have hu : 0 ≤ u := by unfold u p; linarith
  have hv : u+1/10 ≤ p := by unfold u p; linarith
  have ht : 0 ≤ t := by unfold t endpoint p a; linarith
  have htp : t ≤ p := by unfold t endpoint p a; linarith
  have hta : t ≤ a := by unfold t endpoint p a; linarith
  have hleft : t ≤ u := by unfold t endpoint u p a; linarith
  have hright : u+1/10+p ≤ t-a+1 := by unfold u t endpoint p a; linarith
  have hkh : 1 ≤ k*h := by unfold k; linarith only [hh,he]
  have htest : k*(2/5*h) ≤ a := by unfold k a; linarith only [he]
  have hcost : sharpCost p p a = t^2 := by
    have hc : centre p p a = t := by
      change max 0 (min (min p p) (min a t)) = t
      rw [min_self, min_eq_right hta, min_eq_right htp, max_eq_right ht]
    rw [sharpCost, hc, trial]
    unfold t endpoint
    ring
  let P := input (arc p p) k u
  let T := output (arc a t) k u
  refine ⟨P,T,input_band (arc_profile p p) k u, output_profile (arc_profile a t) k u,
    ?_, output_tested ha t u hk hkh htest, ?_⟩
  · have hm := input_mass hp (n := n) (e := 1/10) (k := k) rfl (by norm_num) hu hv
    apply mul_left_cancel₀ hk.ne'
    change k * mass (input (arc p p) k u) = k * (2/5)
    rw [hm]
    unfold k p
    linarith only [he]
  · have hz := empty_corner ha hleft hright
    have hs := cost_scale (arc_profile p p) (arc_profile a t)
      (arc_periodic p p) (arc_periodic a t) (n := n) (k := k) rfl (by norm_num) hz
    change k^2 * triple P P T = (n : ℝ)^2 *
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, arc p p x * arc p p y *
        arc a (endpoint p p a) (x+y)) at hs
    rw [unit_integral hp hp ha, hcost, ← mul_pow] at hs
    have hid : (n : ℝ)*t = k * (1/5-(1/10)/k) / 2 := by
      rw [mul_sub, mul_div_cancel₀ _ hk.ne']
      unfold k t endpoint p a
      linarith only [he]
    rw [hid] at hs
    change triple P P T = (1/5-(1/10)/k)^2 / 4
    apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
    rw [hs]
    ring

theorem sharpCost_two_fifths :
    sharpCost (2/5) (2/5) (2/5) = 1/100 := by
  norm_num [sharpCost, centre, trial, min_def, max_def]

/-- The explicit drift forces a loss of at least `17 h / 2420` on every reciprocal mesh. -/
theorem drift_loss (hh : 0 < h) (he : (n : ℝ)*h = 1) :
    ∃ P T : ℝ → ℝ, Band P ∧ Profile T ∧ mass P = 2/5 ∧ Tested T h (2/5) ∧
      triple P P T + (17/2420)*h ≤ sharpCost (2/5) (2/5) (2/5) := by
  obtain ⟨P,T,hp,ht,hm,hw,hj⟩ := drift_attain hh he
  refine ⟨P,T,hp,ht,hm,hw,?_⟩
  have hn : 1 ≤ (n : ℝ) := by
    have hp : 0 < n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he)
    exact_mod_cast hp
  have hh1 : h ≤ 1 := by linarith only [he,mul_le_mul_of_nonneg_right hn hh.le]
  let d := (1/10)/((n : ℝ)+1/10)
  have hk : 0 < (n : ℝ)+1/10 := by positivity
  have hd : h/11 ≤ d := by
    unfold d
    rw [le_div_iff₀ hk]
    linarith only [he,hh1]
  have hd' : d ≤ 1/11 := by
    unfold d
    rw [div_le_iff₀ hk]
    linarith only [hn]
  rw [sharpCost_two_fifths,hj]
  change (1/5-d)^2/4 + (17/2420)*h ≤ 1/100
  have hb := mul_le_mul hd (show 17/55 ≤ 2/5-d by linarith only [hd'])
    (by norm_num) (by linarith only [hh,hd] : 0 ≤ d)
  linarith only [hb]

end LocalPollard
