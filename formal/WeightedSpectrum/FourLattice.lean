import WeightedSpectrum.FourBinary
import WeightedSpectrum.FourPath

/-! Integer dyadic numerators at every nonnegative partial height.
Complete excursions are replaced by binary words as functions. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Letter Finset

variable {S : System} {w : Word} {u e d : ℕ}

theorem Walk.formula (p : S.Walk w e u) :
    ∃ v : ℕ, ∀ x : ℝ, S.act w x = ((S.a : ℝ)^e*x+v)/2^u := by
  have ha := S.a_pos.ne'
  have hb := S.b_pos.ne'
  induction p with
  | nil => exact ⟨0, fun x => by simp⟩
  | @rise w e u _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨S.b*v, fun x => ?_⟩
    rw [act_append, hv]
    simp only [act_cons, act_nil, letter, Nat.cast_mul, pow_succ, pow_add, ← S.b_eq]
    field_simp
  | @fall w e u _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v, fun x => ?_⟩
    rw [act_append, hv]
    simp only [act_cons, act_nil, letter, pow_succ]
    field_simp
  | @neutral w e u _ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨S.a^e*j.val+2*v, fun x => ?_⟩
    rw [act_append, hv]
    simp only [act_cons, act_nil, letter, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp
    ring

theorem Walk.dyadic (p : S.Walk w 0 u) :
    ∃ v < 2^u, S.act w = S.act (binary u v) := by
  obtain ⟨v,hv⟩ := p.formula
  simp only [pow_zero, one_mul] at hv
  have he := (S.act_range w (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
    ⟨zero_le_one,le_rfl⟩)).2
  rw [hv] at he
  have h := (div_le_iff₀ (show (0:ℝ) < 2^u by positivity)).mp he
  have hlt : (v : ℝ) < 2^u := by linarith
  have ht : v < 2^u := by exact_mod_cast hlt
  exact ⟨v, ht, funext fun x => (hv x).trans (S.binary_act ht x).symm⟩

theorem Walk.weight_formula (p : S.Walk w e u) {f : Letter → ℝ}
    {x y : ℝ} (hy : y ≠ 0) (hh : f high = x^S.k/y)
    (hl : f low = y) (hb : ∀ j, f (bit j) = x) :
    weight f w = x^u/y^e := by
  induction p with
  | nil => simp
  | rise _ ih =>
    rw [weight_append, ih, weight_cons, weight_nil, hh, pow_add, pow_succ]
    field_simp
  | fall _ ih =>
    rw [weight_append, ih, weight_cons, weight_nil, hl, pow_succ]
    field_simp
  | neutral _ j ih =>
    rw [weight_append, ih, weight_cons, weight_nil, hb, pow_succ]
    field_simp

theorem Record.weight_formula (p : S.Record w u d) {f : Letter → ℝ}
    {x y : ℝ} (hy : y ≠ 0) (hh : f high = x^S.k/y)
    (hl : f low = y) (hb : ∀ j, f (bit j) = x) :
    weight f w = x^u*y^d := by
  induction p with
  | nil => simp
  | next _ h ih =>
    rw [weight_append, weight_append, ih, h.weight_formula hy hh hl hb,
      weight_cons, weight_nil, hl, pow_add, pow_succ]
    ring

theorem factor_repr (S : System) :
    S.factor high = (1/2 : ℝ)^S.k/(1/(S.a : ℝ)) := by
  rw [factor, S.b_eq, div_pow, one_pow]
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  exact mul_comm _ _

theorem Record.ratio (p : S.Record w u d) :
    weight S.factor w = (1/2 : ℝ)^u*(1/(S.a : ℝ))^d :=
  p.weight_formula (by have := S.a_pos; positivity) S.factor_repr rfl (fun _ => rfl)

theorem Walk.ratio (p : S.Walk w e u) :
    weight S.factor w = (1/2 : ℝ)^u/(1/(S.a : ℝ))^e :=
  p.weight_formula (by have := S.a_pos; positivity) S.factor_repr rfl (fun _ => rfl)

theorem Record.compress (p : S.Record w u d) (f : Letter → ℝ)
    {x y : ℝ} (hl : f low = y) (hb : ∀ j, f (bit j) = x) :
    ∃ z : Word, z.length = u+d ∧ weight f z = x^u*y^d ∧ S.act w = S.act z := by
  induction p with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | @next v w u d l _ h ih =>
    obtain ⟨z,hz,hw,he⟩ := ih
    obtain ⟨t,_,ht⟩ := h.dyadic
    refine ⟨z ++ binary l t ++ [low], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, binary_length, hz]
      omega
    · rw [weight_append, weight_append, hw, binary_weight hb, weight_cons,
        weight_nil, hl, pow_add, pow_succ]
      ring
    · funext r
      simp only [act_append, he, ht]

end WeightedSpectrum.Four.System
