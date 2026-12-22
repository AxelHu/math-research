import PrimeEntropy.Shift.Edges
import PrimeEntropy.Shift.Gerber
import PrimeEntropy.Tail.Adjacent
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A shift inequality without a missing atom

On a cycle of length at least four every binary supporting line
`σ t + c` gives the stronger line `σ t + c (2 - TV)`. The correction
at the last four sorted atoms is essential for fully supported laws.
Pinsker's inequality then eliminates the unknown variation.
-/

noncomputable section

open Real Finset EntropySubgroups.Section PrimeEntropy.Tail

namespace PrimeEntropy.Shift

/-- Intercept of a binary supporting line. -/
def gerberOffset (θ r : ℝ) : ℝ :=
  binEntropy (θ + (1 - 2 * θ) * r) - gerberSlope θ r * binEntropy r

variable {θ r : ℝ}

theorem gerberOffset_nonneg (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) : 0 ≤ gerberOffset θ r := by
  have hx : r ≤ θ+(1-2*θ)*r := by nlinarith
  have hw : θ+(1-2*θ)*r ≤ (2:ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    nlinarith
  have he := binEntropy_strictMonoOn.monotoneOn
    (Set.mem_Icc.mpr ⟨hr.le,hx.trans hw⟩) (Set.mem_Icc.mpr ⟨hr.le.trans hx,hw⟩) hx
  unfold gerberOffset
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (binEntropy_nonneg hr.le (by linarith))
    (gerberSlope_lt_one hθ hθ' hr hr').le).trans he)

private theorem pair_of_fraction (a t : ℝ) :
    pairEntropy (a*(1-t)) (a*t) = a * binEntropy t := by
  rw [pairEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show a*(1-t)+a*t=a by ring, negMulLog_mul, negMulLog_mul]
  ring

/-- The two opposite edge costs give precisely the binary gain, with
the sum of the endpoint masses as weight. -/
theorem edge_pair_bound (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    gerberOffset θ r * (x+y) - (1-gerberSlope θ r) * pairEntropy x y ≤
      edge θ x y + edge θ y x := by
  have hx := hy.trans hxy
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hz : x = 0 := by linarith
    have hw : y = 0 := by linarith
    simp [hz,hw,edge_self,pairEntropy]
  let t := y/(x+y)
  let w := θ+(1-2*θ)*t
  have ht : 0 ≤ t := div_nonneg hy h.le
  have ht' : t ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  have he : (x+y)*t = y := mul_div_cancel₀ _ h.ne'
  have hf : (x+y)*(1-t) = x := by rw [mul_sub, mul_one, he]; ring
  have hg : (x+y)*w = (1-θ)*y+θ*x := by
    unfold w
    rw [mul_add, mul_left_comm, he]
    ring
  have hh : (x+y)*(1-w) = (1-θ)*x+θ*y := by
    rw [mul_sub, mul_one, hg]
    ring
  have heq := pair_of_fraction (x+y) t
  rw [he,hf] at heq
  have heq' := pair_of_fraction (x+y) w
  rw [hg,hh] at heq'
  have hj := mul_le_mul_of_nonneg_left (gerber_tangent hθ hθ' hr hr' ht ht') h.le
  unfold edge gerberOffset
  unfold pairEntropy at heq heq' ⊢
  rw [show (1-θ)*x+θ*y+((1-θ)*y+θ*x) = x+y by ring] at heq'
  linarith only [heq,heq',hj,congrArg (fun a => gerberSlope θ r * a) heq]

variable {n : ℕ} [NeZero n] {T : ZMod n → ℝ}

private lemma sorted (T : ZMod n → ℝ) :
    ∃ (e : Fin n ≃ ZMod n) (m : ℕ → ℝ), (∀ i : Fin n, m i.val = T (e i)) ∧
      AntitoneOn m (Set.Iio n) := by
  let a := (Fintype.equivFinOfCardEq (ZMod.card n)).symm
  let f (i : Fin n) := -T (a i)
  let e := (Tuple.sort f).trans a
  let m (i : ℕ) := if h : i < n then T (e ⟨i,h⟩) else 0
  refine ⟨e, m, fun i => ?_, ?_⟩
  · simp [m]
  intro i hi j hj hij
  change i < n at hi
  change j < n at hj
  have h := Tuple.monotone_sort f (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
  simp only [Function.comp_apply,f,neg_le_neg_iff] at h
  simpa only [m,dif_pos hi,dif_pos hj,e,Equiv.trans_apply] using h

omit [NeZero n] in
private theorem sum_neighbors (m : ℕ → ℝ) (hn : 0 < n) (h : ∑ i ∈ range n, m i = 1) :
    ∑ i ∈ range (n-1), (m i + m (i+1)) = 2 - m 0 - m (n-1) := by
  have h₁ := sum_range_succ m (n-1)
  have h₂ := sum_range_succ' m (n-1)
  rw [Nat.sub_add_cancel hn,h] at h₁ h₂
  rw [sum_add_distrib]
  linarith

/-- The full-support cyclic bound. The oscillation of the ordered atoms
is replaced by total variation in the statement. -/
theorem shiftOne_adjacent (hn : 4 ≤ n) (hT : IsLaw T) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) :
    gerberSlope θ r * H T + gerberOffset θ r * (2-tv T (shiftOne T)) ≤
      H (mix θ T (shiftOne T)) := by
  obtain ⟨e,m,hs,hm⟩ := sorted T
  have hp (i : ℕ) (hi : i < n) : 0 ≤ m i := by
    rw [show m i = T (e ⟨i,hi⟩) from hs ⟨i,hi⟩]
    exact hT.1 _
  have hmass : (∑ i ∈ range n, m i) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv e _ T hs).trans hT.2
  have hent : (∑ i ∈ range n, negMulLog (m i)) = H T := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => negMulLog (m i)), H_eq_sum_negMulLog]
    exact Fintype.sum_equiv e _ _ fun i => congrArg negMulLog (hs i)
  have hadj := adjacent_le hn hp hm
  rw [hmass,hent,negMulLog_one,sub_zero] at hadj
  have he := edges_le hT hθ.le (by linarith) e hs hm
  have hpair := sum_le_sum (s := range (n-1)) (fun i hi => by
    have hi' := mem_range.mp hi
    exact edge_pair_bound hθ hθ' hr hr' (hp (i+1) (by omega))
      (hm (show i ∈ Set.Iio n from by change i < n; omega)
        (show i+1 ∈ Set.Iio n from by change i+1 < n; omega) (Nat.le_succ i)))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_neighbors m (by omega) hmass] at hpair
  have hosc : m 0 - m (n-1) ≤ tv T (shiftOne T) := by
    have h0 : m 0 = T (e ⟨0,by omega⟩) := hs ⟨0,by omega⟩
    have hl : m (n-1) = T (e ⟨n-1,by omega⟩) := hs ⟨n-1,by omega⟩
    rw [h0,hl]
    exact sub_le_tv_shiftOne hT _ _
  have hcost : gerberOffset θ r ≤ (1-gerberSlope θ r) * log 2 := by
    unfold gerberOffset
    linarith only [gerber_tangent_high hθ hθ' hr hr' (le_refl (log 2))]
  have hp1 := sub_nonneg.mpr (gerberSlope_lt_one hθ hθ' hr hr').le
  linarith only [he, hpair, mul_le_mul_of_nonneg_left hadj hp1,
    mul_le_mul_of_nonneg_left hosc (gerberOffset_nonneg hθ hθ' hr hr'),
    mul_le_mul_of_nonneg_left hcost (hp (n-1) (by omega))]

/-- Any weight leaving a nonnegative variation coefficient works.
The free parameter `m` is the point where the TV square is linearized. -/
theorem shiftOne_combined (hn : 4 ≤ n) (hT : IsLaw T) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) {w β σ c m : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 2*θ*(1-θ))
    (hσ : σ ≤ gerberSlope θ r) (hc : c ≤ gerberOffset θ r)
    (hline : w*c ≤ (1-w)*2*β*m) :
    (1-w*(1-σ)) * H T + (2*w*c - (1-w)*β*m^2) ≤ H (mix θ T (shiftOne T)) := by
  let t := tv T (shiftOne T)
  have ht : 0 ≤ t := by
    unfold t tv
    positivity
  have ht' : t ≤ 1 := by
    have bound := sum_le_sum (s := univ) (fun i _ =>
      (abs_sub (T i) (shiftOne T i)).trans_eq
        (congrArg₂ (· + ·) (abs_of_nonneg (hT.1 i))
          (abs_of_nonneg ((shiftOne_isLaw hT).1 i))))
    rw [sum_add_distrib,hT.2,(shiftOne_isLaw hT).2] at bound
    change (∑ i, |T i - shiftOne T i|) / 2 ≤ 1
    linarith only [bound]
  have hH : 0 ≤ H T := by rw [← Φ_eq_H hT]; exact Φ_nonneg hT.1
  have ha := shiftOne_adjacent hn hT hθ hθ' hr hr'
  have hs : σ * H T + c * (2-t) ≤ H (mix θ T (shiftOne T)) :=
    (add_le_add (mul_le_mul_of_nonneg_right hσ hH)
      (mul_le_mul_of_nonneg_right hc (by linarith only [ht'] : 0 ≤ 2-t))).trans ha
  have hp := pinsker_tv hT (shiftOne_isLaw hT) hθ.le (show θ ≤ 1 by linarith)
  rw [H_shiftOne] at hp
  have hv : H T + β*(2*m*t-m^2) ≤ H (mix θ T (shiftOne T)) := by
    change (1-θ)*H T + θ*H T + 2*θ*(1-θ)*t^2 ≤ _ at hp
    linarith only [hp,mul_le_mul_of_nonneg_right hβ' (sq_nonneg t),
      mul_nonneg hβ (sq_nonneg (t-m))]
  linarith only [mul_le_mul_of_nonneg_left hs hw,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw'),
    mul_le_mul_of_nonneg_right hline ht]

end PrimeEntropy.Shift
