import LatticeRead.Monotone

/-! # Phase-uniform control on the full height line -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}

variable {h : ℝ} {F : ℝ → ℝ}

/-- A two-ended comparison, used to keep the constants uniform in the phase. -/
def Envelope (F : ℝ → ℝ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ t, |F t - max 0 t| ≤ A

theorem has_envelope (hh : 0 < h) (c : Controlled p m h F)
    (hp : ∀ t, 0 ≤ F t) : ∃ A, Envelope F A := by
  obtain ⟨B,hb⟩ := c.bounded 0
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let T := max 0 ((N:ℝ)*h)
  have ht : 0 ≤ T := le_max_left _ _
  have ht' : (N:ℝ)*h ≤ T := le_max_right _ _
  have hx := hp T
  have hy := abs_nonneg B
  refine ⟨F T + T + |B| + h,by linarith,fun t ↦ ?_⟩
  rcases le_total t T with hv|hv
  · have hq := max_le ht hv
    have hw := le_max_left 0 t
    have hu := c.mono hv
    rw [abs_le]
    constructor <;> linarith only [hp t,hq,hw,hu,hx,hy,ht,hh]
  have hz : 0 ≤ t := ht.trans hv
  let n : ℤ := ⌊t/h⌋
  have hn : N ≤ n := Int.le_floor.mpr ((le_div_iff₀ hh).mpr (ht'.trans hv))
  have he : (n:ℝ)*h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le _)
  have he' : t < ((n:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  have hu := c.mono he
  have hv' := c.mono he'.le
  have h0 := hN n hn
  have h1 := hN (n+1) (by omega)
  simp only [sample,zero_add,Int.cast_add,Int.cast_one,abs_le] at h0 h1
  rw [max_eq_right hz,abs_le]
  constructor <;> linarith only [hx,ht,hh,hu,hv',h0,h1,he,he',le_abs_self B]

variable {A : ℝ}

lemma Envelope.delta (e : Envelope F A) (hh : 0 < h) (x : ℝ) (n : ℤ) :
    |diff (sample h F x) n| ≤ 2*A+h := by
  let t := x+n*h
  have h0 := abs_le.mp (e.2 t)
  have h1 := abs_le.mp (e.2 (t+h))
  have he : max 0 t ≤ max 0 (t+h) :=
    max_le_max_left _ (le_add_of_nonneg_right hh.le)
  have he' : max 0 (t+h) ≤ max 0 t + h :=
    max_le (by linarith [le_max_left 0 t]) (add_le_add_left (le_max_right 0 t) _)
  rw [diff,sample,sample,Int.cast_add,Int.cast_one,
    show x + ((n:ℝ)+1)*h = t+h by unfold t; ring,abs_le]
  unfold t at *
  constructor <;> linarith only [h0,h1,he,he',hh]

lemma Envelope.sample_shift (e : Envelope F A) (hh : 0 < h)
    {x R : ℝ} (hx : |x| ≤ R) {n : ℤ} (hn : 0 ≤ n) (j : ℤ) :
    |sample h F x (n+j)| ≤ A + R + |(j:ℝ)| *h := by
  obtain ⟨hl,hu⟩ := abs_le.mp (e.2 (x+((n+j:ℤ):ℝ)*h))
  have hl' := le_max_right 0 (x+((n+j:ℤ):ℝ)*h)
  have hn' : 0 ≤ (n:ℝ)*h := mul_nonneg (by exact_mod_cast hn) hh.le
  have hr := (abs_nonneg _).trans hx
  have hj := mul_le_mul_of_nonneg_right (neg_le_abs (j:ℝ)) hh.le
  have hj' : 0 ≤ |(j:ℝ)| *h := by positivity
  have hu' : max 0 (x+((n+j:ℤ):ℝ)*h) ≤ ((n+j:ℤ):ℝ)*h+R+|(j:ℝ)| *h := by
    rw [Int.cast_add]
    exact max_le (by linarith only [hj,hr,hn']) (by linarith only [(abs_le.mp hx).2,hj'])
  rw [sample,abs_le]
  constructor <;> linarith only [hl,hu,hl',hu',hj',(abs_le.mp hx).1]

lemma Envelope.window (e : Envelope F A) (hh : 0 < h)
    (w : Walk p m) {x R : ℝ} (hx : |x| ≤ R) (n : ℤ) (hn : 0 ≤ n) :
    smooth p m (sample h F x) 0 - smooth p m (sample h F x) n ≤
      ∑ u ∈ taps m, p u.1 * (2*(A + R + |(u.2.2:ℝ)| *h)) := by
  rw [smooth,smooth,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (w.pos _).le
  linarith only [(abs_le.mp (e.sample_shift hh hx le_rfl u.2.2)).2,
    (abs_le.mp (e.sample_shift hh hx hn u.2.2)).1]

end LatticeRead.RightPhase
end
