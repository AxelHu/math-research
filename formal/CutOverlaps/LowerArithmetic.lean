import CutOverlaps.ProjectedRate

/-! Choose fixed slopes, a fixed block length, and finally
the number of whole blocks readable at the available precision. -/

noncomputable section
open Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.ProfileArithmetic

variable {s t χ a c : ℝ} {m : ℕ}

theorem slopes (pos : 0 < χ) (target : t < s/χ) :
    ∃ a c : ℝ, χ < a ∧ t*a < c ∧ c < s := by
  have low := (lt_div_iff₀ pos).mp target
  have ct : ContinuousAt (fun z : ℝ => t*z) χ := by fun_prop
  have small := (ct.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi χ))).eventually
    (gt_mem_nhds low)
  obtain ⟨a,ha,hit⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] χ, χ < x from self_mem_nhdsWithin).and
    small).exists
  obtain ⟨c,mid,last⟩ := exists_between (show t*a < s from hit)
  exact ⟨a,c,ha,mid,last⟩

theorem chunk_size {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (p : Process A) (lt : c < s) :
    ∃ m : ℕ, 0 < m ∧ m*c ≤ m*s-exteriorInfo p m-3 := by
  have v : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have q := (out p).add (v.const_mul 3)
  rw [mul_zero,add_zero] at q
  obtain ⟨m,hm,hmul⟩ := ((eventually_gt_atTop 0).and (q.eventually
    (gt_mem_nhds (sub_pos.mpr lt)))).exists
  refine ⟨m,hm,?_⟩
  change exteriorInfo p m / m + 3*(m:ℝ)⁻¹ < s-c at hmul
  rw [←div_eq_mul_inv,←add_div] at hmul
  have h := (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp hmul
  linarith only [h]

theorem chunks (ha : 0 < a) (ht : 0 ≤ t) (gap : t*a < c) (hm : 0 < m) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ k : ℕ, (k*m:ℕ)*a+C ≤ L ∧ t*L ≤ k*(m*c) := by
  have pos : 0 < c := (mul_nonneg ht ha.le).trans_lt gap
  have p : 0 < (m:ℝ)*c := by positivity
  have first := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((m*a+C)*c/(c-t*a)))
  filter_upwards [first] with L h
  let r := t*L/(m*c)
  have nn : 0 ≤ r := by unfold r; positivity
  refine ⟨⌈r⌉₊,?_,(div_le_iff₀ p).mp (Nat.le_ceil r)⟩
  have up := ((lt_div_iff₀ p).mp (show (⌈r⌉₊:ℝ) < (t*L + m*c)/(m*c) by
    rw [add_div,div_self p.ne']; exact Nat.ceil_lt_add_one nn)).le
  have q := (div_le_iff₀ (sub_pos.mpr gap)).mp h
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ pos
  linarith only [q,mul_le_mul_of_nonneg_right up ha.le]

end CutOverlaps.ProfileArithmetic
