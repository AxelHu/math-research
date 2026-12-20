import QuarterGap.Grid

/-! Transversality of the discrete dilations, including the last shell
where the two low samples may coincide. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A : Type*} {X Y : A → ℝ} {a b : A} {k i : ℕ}

theorem two_hits {m n : Param k}
    (hm : observe X Y m b = observe X Y m a)
    (hn : observe X Y n b = observe X Y n a)
    (hy : width k i ≤ 2 * |Y b - Y a|) :
    (m.val : ℝ) - n.val ≤ 4 * 2^i := by
  let d := Y b - Y a
  let x := X b - X a
  have h : |(dilation m - dilation n) * d| ≤ 2 := by
    rw [show (dilation m - dilation n) * d = (x + dilation m*d) - (x + dilation n*d) by ring]
    apply (abs_sub _ _).trans
    exact (add_le_add (observe_diff hm) (observe_diff hn)).trans_eq (by norm_num)
  rw [abs_mul] at h
  have hu : |dilation m-dilation n| * width k i ≤ 4 := by
    have ht := mul_le_mul_of_nonneg_left hy (abs_nonneg (dilation m - dilation n))
    unfold d at h
    linarith
  have he : ((m.val : ℝ) - n.val) / 2^i = (dilation m-dilation n) * width k i := by
    rw [width_value]
    unfold dilation
    field_simp
    ring
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^i)).mp
  rw [he]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold width; positivity)).trans hu

theorem parameter_count (s : Finset (Param k)) (hi : i ≤ k)
    (hh : ∀ m ∈ s, observe X Y m b = observe X Y m a)
    (hy : i < k → width k i ≤ 2 * |Y b - Y a|) :
    (s.card : ℝ) ≤ 5 * 2^i := by
  rcases hi.eq_or_lt with rfl|hlt
  · have hc := card_le_univ s
    rw [Fintype.card_fin] at hc
    have he : (s.card : ℝ) ≤ (2 : ℝ)^i := by exact_mod_cast hc
    linarith [show 0 < (2 : ℝ)^i by positivity]
  let f : Param k → ℤ := fun m => m.val
  have hf : Function.Injective f := by
    intro m n h
    apply Fin.ext
    exact Int.ofNat_inj.mp h
  have hd : ∀ x ∈ s.image f, ∀ y ∈ s.image f, (x : ℝ) - y ≤ 4 * 2^i := by
    intro x hx y hy'
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy'
    simp only [f,Int.cast_natCast]
    exact two_hits (hh _ hm) (hh _ hn) (hy hlt)
  have hu := integer_count _ (by positivity) hd
  rw [card_image_of_injective _ hf] at hu
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)]

theorem transverse (D : A → ℕ) {e : ℝ} (he : 5 ≤ exp e) (hi : i ≤ k)
    (hy : i < k → width k i ≤ 2 * |Y b - Y a|) :
    hit (uniform k) D (observe X Y) a b ≤ exp (e + bits i - bits k) := by
  rw [hit,uniform_weight,exp_sub,exp_add,bits_exp,bits_exp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  apply parameter_count (X := X) (Y := Y) _ hi _ hy
  intro m hm
  exact (Prod.mk.inj (mem_filter.mp hm).2).2

end QuarterGap
