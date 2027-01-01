import LatticeRead.Scalar

/-! # One recurrent lattice sample and all right-continuous phases -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section FloorCap

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {a : ℤ → ℝ}

lemma majorize (w : Walk p m) (h : Submean p m a) (c : ℝ) :
    Submean p m (fun n ↦ max (a n) c) := by
  intro n
  apply max_le
  · exact (h n).trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_max_left _ _) (w.pos i).le)
  calc
    c = ∑ i, p i * c := by rw [← Finset.sum_mul,w.total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_max_right _ _) (w.pos i).le

lemma bounded_of_frequent (w : Walk p m) (h : Submean p m a) {c d : ℝ}
    (hu : ∀ᶠ n in atTop, a n ≤ d) (hl : ∃ᶠ n in atTop, c ≤ a n) :
    Bounded a := by
  let b := fun n ↦ max (a n) (c-1)
  have hb : Bounded b := by
    refine ⟨max (1-c) (max d (c-1)),?_⟩
    filter_upwards [hu] with n hn
    refine abs_le.mpr ⟨?_,max_le (hn.trans ((le_max_left _ _).trans (le_max_right _ _))) ?_⟩
    · exact le_trans (by linarith [le_max_left (1-c) (max d (c-1))]) (le_max_right (a n) (c-1))
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have he : Tendsto b atTop (𝓝 (limsup b atTop)) :=
    convergence w (majorize w h _) hb
  have hl' : c ≤ limsup b atTop := by
    by_contra! hh
    obtain ⟨n,hn,hn'⟩ := (hl.and_eventually (he.eventually_lt_const hh)).exists
    exact not_lt_of_ge (hn.trans (le_max_left _ _)) hn'
  have hh := he.eventually_const_lt (show c-1 < limsup b atTop by linarith)
  obtain ⟨K,hK⟩ := hb
  refine ⟨K,?_⟩
  filter_upwards [hh,hK] with n hn hk
  have hv : b n = a n :=
    max_eq_left ((lt_max_iff.mp hn).resolve_right (lt_irrefl _)).le
  rwa [hv] at hk

end FloorCap

section Sampled

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}

def sample (h : ℝ) (B : ℝ → ℝ) (x : ℝ) (n : ℤ) := B (x+n*h) - n*h

def limitAt (h : ℝ) (B : ℝ → ℝ) (x : ℝ) := limsup (sample h B x) atTop

def Below (p : L → ℝ) (m : L → ℤ) (h : ℝ) (B : ℝ → ℝ) :=
  ∀ x, B x ≤ ∑ i, p i * B (x + m i * h)

lemma lattice (w : Walk p m) (hb : Below p m h B) (x : ℝ) :
    Submean p m (sample h B x) := by
  intro n
  have he : ∑ i, p i * (((n + m i : ℤ) : ℝ) * h) = n*h := by
    simp_rw [Int.cast_add,add_mul,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,w.total,one_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,w.mean,zero_mul,add_zero]
  simp only [sample,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  simp_rw [Int.cast_add,add_mul,← add_assoc]
  exact sub_le_sub (hb _) le_rfl

structure Controlled (p : L → ℝ) (m : L → ℤ) (h : ℝ) (B : ℝ → ℝ) : Prop where
  below : Below p m h B
  bounded : ∀ x, Bounded (sample h B x)
  mono : Monotone B
  right : ∀ x, ContinuousWithinAt B (Ici x) x

namespace Controlled
variable (w : Walk p m) (H : Controlled p m h B)
include w H

theorem limit (x : ℝ) :
    Tendsto (sample h B x) atTop (𝓝 (limitAt h B x)) :=
  convergence w (lattice w H.below x) (H.bounded x)

theorem infimum (x : ℝ) :
    width p m * limitAt h B x = ⨅ n, smooth p m (sample h B x) n :=
  formula w (lattice w H.below x) (H.bounded x)

theorem monotone : Monotone (limitAt h B) := by
  intro x y he
  exact le_of_tendsto_of_tendsto' (H.limit w x) (H.limit w y)
    (fun _ ↦ sub_le_sub (H.mono (add_le_add_left he _)) le_rfl)

end Controlled

end Sampled

section Right

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}

namespace Controlled
variable (w : Walk p m) (H : Controlled p m h B)
include w H

omit w in
lemma window_right (x : ℝ) (n : ℤ) :
    ContinuousWithinAt (fun y ↦ smooth p m (sample h B y) n) (Ici x) x := by
  apply tendsto_finset_sum
  intro i _
  apply Tendsto.const_mul
  apply Tendsto.sub_const
  refine (H.right _).tendsto.comp ?_
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(tendsto_nhdsWithin_of_tendsto_nhds ?_).add_const _,?_⟩
  · exact tendsto_id
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact add_le_add_left (show x ≤ y from hy) _

theorem right_limit (x : ℝ) : ContinuousWithinAt (limitAt h B) (Ici x) x := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hc.trans_le (H.monotone w hy)
  intro c hc
  have hm := mul_lt_mul_of_pos_left hc (width_pos w)
  rw [H.infimum w x] at hm
  obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt hm
  filter_upwards [(H.window_right x n).tendsto.eventually_lt_const hn] with y hy
  apply lt_of_mul_lt_mul_left _ (width_pos w).le
  rw [H.infimum w y]
  exact (ciInf_le (falling w (lattice w H.below y) (H.bounded y)).2 n).trans_lt hy

end Controlled

end Right

section Shifts

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}

lemma grid_atTop (hh : 0 < h) : Tendsto (fun n : ℤ ↦ (n:ℝ)*h) atTop atTop :=
  Tendsto.atTop_mul_const hh tendsto_intCast_atTop_atTop

theorem spread (hh : 0 < h) (hm : Monotone B)
    (hb : Bounded (sample h B 0)) (x : ℝ) : Bounded (sample h B x) := by
  obtain ⟨k,hk⟩ := ((grid_atTop hh).eventually (eventually_ge_atTop |x|)).exists
  obtain ⟨K,hK⟩ := hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp hk
  refine ⟨K+k*h,?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop k tendsto_id).eventually hK,
    (tendsto_atTop_add_const_right atTop (-k) tendsto_id).eventually hK] with n hn hn'
  simp only [sample,id_eq,zero_add,Int.cast_add,Int.cast_neg] at hn hn'
  have ha := hm (show x+n*h ≤ (n+k)*h by linarith)
  have hc := hm (show (n+ -(k:ℝ))*h ≤ x+n*h by linarith)
  rw [sample,abs_le]
  constructor
  · linarith only [hc,(abs_le.mp hn').1]
  · linarith only [ha,(abs_le.mp hn).2]

theorem of_window (w : Walk p m) (hh : 0 < h) (hb : Below p m h B) (hm : Monotone B)
    (hr : ∀ x, ContinuousWithinAt B (Ici x) x) {c d : ℝ}
    (hu : ∀ᶠ n in atTop, sample h B 0 n ≤ d)
    (hl : ∃ᶠ n in atTop, c ≤ sample h B 0 n) :
    Controlled p m h B :=
  ⟨hb,spread hh hm (bounded_of_frequent w (lattice w hb 0) hu hl),hm,hr⟩

end Shifts

section Recurrent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C : Ω → ℝ → ℝ} {d h : ℝ} {A : ℝ≥0∞}

theorem recurrent {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (ha : A ≠ ∞)
    (hu : ∀ n, ∫⁻ b, f n b ∂μ ≤ A) :
    ∀ᵐ b ∂μ, ∃ N : ℕ, ∃ᶠ n in atTop, f n b < N := by
  have hh : (∫⁻ b, liminf (fun n ↦ f n b) atTop ∂μ) < ∞ := by
    refine lt_of_le_of_lt ((lintegral_liminf_le hf).trans ?_) (lt_top_iff_ne_top.mpr ha)
    exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hu))
  filter_upwards [ae_lt_top (Measurable.liminf hf) hh.ne] with b hb
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hb.ne
  exact ⟨N,frequently_lt_of_liminf_lt (h := hN)⟩

theorem laplace_return (hf : ∀ t, Measurable fun b ↦ C b t) (ha : A ≠ ∞)
    (hu : ∀ n : ℕ, (∫⁻ b, ENNReal.ofReal (exp (1/2 * |C b (n*h) - n*h - d|)) ∂μ) ≤ A) :
    ∀ᵐ b ∂μ, ∃ c : ℝ, ∃ᶠ n in atTop, c ≤ sample h (C b) 0 n := by
  have hm (n : ℕ) : Measurable fun b ↦
      ENNReal.ofReal (exp (1/2 * |C b (n*h) - n*h - d|)) := by
    have hab : Measurable (fun b ↦ |C b (n*h)-n*h-d|) :=
      continuous_abs.measurable.comp (((hf _).sub_const _).sub_const _)
    exact (measurable_const.mul hab).exp.ennreal_ofReal
  filter_upwards [recurrent hm ha hu] with b hb
  obtain ⟨N,hN⟩ := hb
  refine ⟨d-2*N,?_⟩
  intro he
  apply hN
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℤ)).eventually he] with n hn
  intro hn'
  have hc := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (le_of_lt hn')
  simp only [sample,zero_add,Int.cast_natCast] at hn
  rw [ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_natCast] at hc
  have he' := add_one_le_exp (1/2 * |C b (n*h) - n*h - d|)
  exact hn (by linarith only [hc,he',neg_le_abs (C b (n*h) - n*h - d)])

end Recurrent

end LatticeRead
end
