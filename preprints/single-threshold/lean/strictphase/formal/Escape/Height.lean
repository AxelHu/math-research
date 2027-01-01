import Escape.Harmonic

/-! # The area ratio, growth and the maximal inequality -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section PlaneSize

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
open scoped InnerProductSpace
open Submodule

def sizes (B : Action V) : Set ℝ :=
  {z | ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ area (B x) (B y) = z}

def width (B : Action V) := sSup (sizes B)

omit [FiniteDimensional ℝ V] in
lemma width_le (B : Action V) {a : ℝ} (h : Width B a) (x : Sphere V) :
    width B ≤ a :=
  csSup_le ⟨_,x.val,x.val,x.property,x.property,rfl⟩
    (by rintro _ ⟨v,w,hv,hw,rfl⟩; exact h v w hv hw)

lemma width_major (B : Action V) : Width B (width B) := by
  intro v w hv hw
  have hb : BddAbove (sizes B) := by
    refine ⟨bound B ^ 2,?_⟩
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact basic_width B _ _ hx hy
  exact le_csSup hb ⟨v,w,hv,hw,rfl⟩

theorem width_le_op (B : Action V) (x : Sphere V) : width B ≤ op B.toLinearMap ^ 2 := by
  apply width_le B _ x
  intro y z hy hz
  rw [sq]
  exact (area_bound _ _).trans (mul_le_mul (unit_le_op _ hy) (unit_le_op _ hz)
    (norm_nonneg _) (op_nn _))

lemma width_nn (B : Action V) (x : Sphere V) : 0 ≤ width B :=
  (area_nonneg _ _).trans (width_major B x.val x.val x.property x.property)

theorem width_trans (B C : Action V) (x : Sphere V) :
    width (B.trans C) ≤ width C * width B := by
  apply width_le _ _ x
  intro y z hy hz
  exact (all_areas (width_major C) (B y) (B z)).trans
    (mul_le_mul_of_nonneg_left (width_major B y z hy hz) (width_nn C x))

theorem width_pos (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V) :
    0 < width B := by
  have h : ℝ ∙ x.val ≠ ⊤ := by
    intro ht
    have he := finrank_span_singleton (K := ℝ) (nz_unit x)
    rw [ht,finrank_top] at he
    exact hd.ne he.symm
  have hn : (ℝ ∙ x.val)ᗮ ≠ ⊥ := fun e ↦ h (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨y,hy,hy'⟩ := (ℝ ∙ x.val)ᗮ.ne_bot_iff.mp hn
  have he := all_areas (width_major B) (B.symm x.val) (B.symm y)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he
  have hp : 0 < area x.val y := by
    rw [area,x.property,mem_orthogonal_singleton_iff_inner_right.mp hy]
    simp only [one_pow,one_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    exact Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr hy') _)
  by_contra! hw
  exact hp.not_ge (he.trans (mul_nonpos_of_nonpos_of_nonneg hw (area_nonneg _ _)))

end PlaneSize

section Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]

def level (B : Action V) (x : Sphere V) :=
  log (width B) - 2 * log ‖B x.val‖

lemma level_ratio (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V) :
    level B x = log (width B / ‖B x.val‖ ^ 2) := by
  rw [level,Real.log_div (width_pos hd B x).ne'
    (pow_ne_zero 2 (RowWalk.norm_pos B x.property).ne'),Real.log_pow]
  norm_num

lemma stretch_chain (B C : Action V) (x : Sphere V) :
    ‖(B.trans C) x.val‖ = ‖B x.val‖ * ‖C (next B x).val‖ := by
  rw [LinearEquiv.trans_apply]
  conv_lhs =>
    rw [← recover_norm (B x.val),map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  rfl

theorem level_chain (hd : 1 < Module.finrank ℝ V) (B C : Action V) (x : Sphere V) :
    level (B.trans C) x ≤ level B x + level C (next B x) := by
  have h := Real.log_le_log (width_pos hd _ x) (width_trans B C x)
  rw [Real.log_mul (width_pos hd _ x).ne' (width_pos hd _ x).ne'] at h
  unfold level
  rw [stretch_chain,Real.log_mul (RowWalk.norm_pos _ x.property).ne'
    (RowWalk.norm_pos _ (next B x).property).ne']
  linarith

abbrev identity (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Action V :=
  LinearEquiv.refl ℝ V

lemma level_start (hd : 1 < Module.finrank ℝ V) (x : Sphere V) :
    level (identity V) x ≤ 0 := by
  have hu : width (identity V) ≤ 1 :=
    width_le _ (fun _ _ hx hy ↦ area_unit hx hy) x
  change log (width (identity V)) - 2 * log ‖x.val‖ ≤ 0
  rw [x.property,Real.log_one,mul_zero,sub_zero]
  exact Real.log_nonpos (width_pos hd _ x).le hu

lemma next_start (x : Sphere V) : next (identity V) x = x := by
  apply Subtype.ext
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [x.property,inv_one,one_smul]

lemma level_bound (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V) :
    level B x ≤ 4 * log (bound B) := by
  have hu := Real.log_le_log (width_pos hd B x) (width_le B (basic_width B) x)
  rw [Real.log_pow] at hu
  have hl := (abs_le.mp (log_bound B x.property)).1
  unfold level
  norm_num at hu
  linarith

open scoped BigOperators
variable {L : Type*} [Fintype L]

def cap (T : L → Action V) := 1 + ∑ i, 4 * log (bound (T i))

theorem cap_positive (T : L → Action V) : 0 < cap T :=
  lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by norm_num) (log_nonneg (bound_one _)))

theorem rise (hd : 1 < Module.finrank ℝ V) (T : L → Action V)
    (x : Sphere V) (B : Action V) (i : L) :
    level (B.trans (T i)) x ≤ level B x + cap T := by
  apply (level_chain hd _ _ _).trans
  refine add_le_add le_rfl ((level_bound hd _ _).trans ?_)
  exact (Finset.single_le_sum (f := fun j ↦ 4 * log (bound (T j)))
    (fun _ _ ↦ mul_nonneg (by norm_num) (log_nonneg (bound_one _))) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

end Energy

section Harmonic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V} {ε : ℝ}

lemma high (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V)
    {t : ℝ} (ht : 0 < t)
    (h : log ((2/t/t)^2) ≤ level B x) :
    (2/t)*‖B x.val‖ ≤ t*op B.toLinearMap := by
  rw [level_ratio hd] at h
  have hx := RowWalk.norm_pos B x.property
  have hh := (Real.log_le_log_iff (by positivity : (0:ℝ) < (2/t/t)^2)
    (div_pos (width_pos hd B x) (pow_pos hx 2))).mp h
  have ha := ((le_div_iff₀ (pow_pos hx 2)).mp hh).trans (width_le_op B x)
  rw [← mul_pow] at ha
  have hb := (sq_le_sq₀ (by positivity) (op_nn _)).mp ha
  rw [div_mul_eq_mul_div] at hb
  exact (div_le_iff₀' ht).mp hb

def chain (p : Measure L) [IsProbabilityMeasure p] (T : L → Action V) :=
  Projection.directions p (fun B : Action V ↦ fun i ↦ B.trans (T i))

structure Monitor (p : Measure L) [IsProbabilityMeasure p] (T : L → Action V) (ε : ℝ) where
  M : ℝ
  H : Sphere V → Action V → ℝ
  pos : 0 < M
  nn : ∀ x B, 0 ≤ H x B
  low : ∀ x, H x (identity V) ≤ ε
  high : ∀ x B, M ≤ level B x → 1 ≤ H x B
  harmonic : ∀ x B, (chain p T).step (H x) B = H x B

theorem monitor (hd : 1 < Module.finrank ℝ V) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) (he : 0 < ε) (u : Sphere V) :
    Nonempty (Monitor p T ε) := by
  letI : MeasurableSpace (Sphere V) := borel _
  letI : BorelSpace (Sphere V) := ⟨rfl⟩
  obtain ⟨μ,hμ,hm⟩ := dual_stationary p T u
  obtain ⟨t,ht,h⟩ := uniform_tube (hm.null_slice hp hs)
    (lt_min (half_pos he) (by norm_num : (0:ℝ) < 1/2))
  refine ⟨1 + |log ((2/t/t)^2)|,fun x ↦ shield μ x.val t,by positivity,
    fun _ _ ↦ mul_nonneg (by norm_num) measureReal_nonneg,?_,?_,
    fun x B ↦ shield_harmonic hm x.val t B⟩
  · intro x
    change 2 * μ.real (shadow (identity V) x.val t) ≤ ε
    rw [identity,shadow_initial]
    linarith [(lt_min_iff.mp (h x)).1]
  · intro x B hb
    exact shield_large B x ht (fun y ↦ (lt_min_iff.mp (h y)).2)
      (high hd B x ht ((le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans hb)))

end Harmonic

end Escape
end
