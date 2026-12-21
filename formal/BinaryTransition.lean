import DependentOverlaps.Reveal.Direct

/-!
# A bias-sensitive exponent for all Boolean sections

The finite comparison and the entropy recursion come from
DependentOverlaps.Reveal. The new steps are the one-site collision estimate
after partial revelation, its conditional entropy consequence and an
exponential tangent estimate at every finite layer.
-/

noncomputable section

namespace BinaryTransition

open Finset DependentOverlaps.Reveal

variable {ι : Type} [DecidableEq ι]

def fair (_ : Bool) : ℝ := 1/2

theorem fair_total : ∑ b, fair b = 1 := by
  norm_num [Fintype.sum_bool, fair]

section Collision

variable (c : Comparison ι Bool) {r : ℝ}

omit [DecidableEq ι] in
/-- Revealing fewer bits preserves the bias bound. -/
theorem row_collision (h : Minorizes c.p c.s fair (1-r))
    {t : Finset ι} {i : ι} (hi : i ∈ t) {x : ι → Bool} (hx : x ∈ c.s) :
    ∑ b, (c.row t x i b)^2 ≤ (1+r^2)/2 := by
  have low (b : Bool) : (1-r) * (1/2) ≤ c.row t x i b :=
    (le_div_iff₀ (mass_pos c.hp t hx)).mpr (h.partial c.hp hi x b)
  have total := c.row_total t hx i
  rw [Fintype.sum_bool] at total ⊢
  rw [show c.row t x i false = 1 - c.row t x i true by linarith only [total]]
  have hl := sub_nonneg.mpr (low true)
  have hr : 0 ≤ 1 - c.row t x i true - (1-r) * (1/2) := by
    linarith only [total, low false]
  linarith only [mul_nonneg hl hr]

/-- For one partial assignment, the likelihood ratio uses only the two
conditional atoms seen by the event. An absent atom contributes zero. -/
theorem fiber_collision (h : Minorizes c.p c.s fair (1-r))
    {t : Finset ι} {i : ι} (hi : i ∈ t) {x : ι → Bool} (hx : x ∈ c.e) :
    mass (fun y => c.q y / mass c.q c.e (t.erase i) y *
      (mass c.p c.s (t.erase i) y / mass c.p c.s t y)^2) c.e t x ≤ (1+r^2)/2 := by
  refine le_trans ?_ (row_collision c h hi (c.sub hx))
  rw [mass, ← sum_fiberwise _ (fun y => y i)]
  refine sum_le_sum fun b _ => ?_
  calc
    _ = (∑ y ∈ fiber c.e t x with y i = b, c.q y / mass c.q c.e (t.erase i) y) *
        (c.row t x i b)^2 := by
      rw [sum_mul]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy, hby⟩ := mem_filter.mp hy
      rw [← hby, c.row_at hi (mem_fiber.mp hy).2]
    _ ≤ _ := by
      rw [fiber_update c.e x hi]
      exact mul_le_of_le_one_left (sq_nonneg _) (normalized_mass_le c.hq _ _)

theorem entropy_increment (h : Minorizes c.p c.s fair (1-r))
    {t : Finset ι} {i : ι} (hi : i ∈ t) :
    Real.log 2 - Real.log (1+r^2) ≤
      c.entropy t - c.entropy (t.erase i) + 2 * (c.kl (t.erase i) - c.kl t) := by
  let v (x : ι → Bool) := mass c.q c.e t x / mass c.q c.e (t.erase i) x *
    (mass c.p c.s (t.erase i) x / mass c.p c.s t x)^2
  let w (x : ι → Bool) := c.q x / mass c.q c.e (t.erase i) x *
    (mass c.p c.s (t.erase i) x / mass c.p c.s t x)^2
  have hv (x) (hx : x ∈ c.e) : 0 < v x :=
    mul_pos (div_pos (mass_pos c.hq _ hx) (mass_pos c.hq _ hx))
      (pow_pos (div_pos (mass_pos c.hp _ (c.sub hx)) (mass_pos c.hp _ (c.sub hx))) 2)
  have hs : (∑ x ∈ c.e, c.q x * v x) ≤ (1+r^2)/2 := by
    calc
      _ = ∑ x ∈ c.e, w x * mass c.q c.e t x :=
        sum_congr rfl fun x _ => by unfold w v; ring
      _ = ∑ x ∈ c.e, c.q x * mass w c.e t x := mass_swap _ _ _ _ _
      _ ≤ ∑ x ∈ c.e, c.q x * ((1+r^2)/2) :=
        sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (fiber_collision c h hi hx) (c.hq x hx).le
      _ = _ := by rw [← sum_mul, c.hq1, one_mul]
  have hl := log_bound c.hq c.hq1 (by positivity : 0 < (1+r^2)/2) v hv hs
  have he : (∑ x ∈ c.e, c.q x * Real.log (v x)) =
      c.entropy t - c.entropy (t.erase i) +
        2 * ∑ x ∈ c.e, c.q x *
          Real.log (mass c.p c.s (t.erase i) x / mass c.p c.s t x) := by
    rw [Comparison.entropy, Comparison.entropy, ← sum_sub_distrib, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have qt := mass_pos c.hq t hx
    have qu := mass_pos c.hq (t.erase i) hx
    have ratio := div_pos (mass_pos c.hp (t.erase i) (c.sub hx))
      (mass_pos c.hp t (c.sub hx))
    unfold v
    rw [Real.log_mul (div_pos qt qu).ne' (pow_pos ratio 2).ne', Real.log_pow,
      Real.log_div qt.ne' qu.ne', Real.log_div qt.ne' (c.hq x hx).ne',
      Real.log_div qu.ne' (c.hq x hx).ne']
    push_cast
    ring
  rw [he, Real.log_div (by positivity) (by norm_num)] at hl
  linarith only [hl, c.increment t (t.erase i)]

/-- The cumulative divergence pays for any shortfall from log 2 - log(1+r²). -/
theorem entropy_budget (h : Minorizes c.p c.s fair (1-r)) (t : Finset ι) :
    (t.card : ℝ) * (Real.log 2 - Real.log (1+r^2)) ≤
      c.entropy t + 2 * (c.kl ∅ - c.kl t) := by
  induction t using Finset.induction_on with
  | empty => simpa using c.entropy_nonneg ∅
  | @insert i t hi ih =>
    have hs := entropy_increment c h (mem_insert_self i t)
    rw [erase_insert hi] at hs
    rw [card_insert_of_notMem hi, Nat.cast_succ]
    linarith only [hs, ih]

theorem layer_budget (h : Minorizes c.p c.s fair (1-r)) {s : Finset ι}
    {j : ℕ} (hj : j ≤ s.card) :
    (j : ℝ) * (Real.log 2 - Real.log (1+r^2)) ≤
      layer s c.entropy j + 2 * (layer s c.kl 0 - layer s c.kl j) := by
  have hsum : (∑ _t ∈ s.powersetCard j, (j : ℝ) * (Real.log 2 - Real.log (1+r^2))) ≤
      ∑ t ∈ s.powersetCard j, (c.entropy t + 2 * (c.kl ∅ - c.kl t)) := by
    refine sum_le_sum fun t ht => ?_
    simpa only [(mem_powersetCard.mp ht).2] using entropy_budget c h t
  rw [sum_const, nsmul_eq_mul, card_powersetCard, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, sum_const, nsmul_eq_mul, card_powersetCard, layer_total _ hj,
    layer_total _ hj] at hsum
  rw [layer_zero]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.choose_pos hj) :
    (0 : ℝ) < s.card.choose j)
  linarith only [hsum]

omit [DecidableEq ι] in
/-- Counting the event in each face improves the entropy cap on every
layer, including the last. No full-support assumption on q is needed. -/
theorem face_entropy {γ : ℝ}
    (faces : ∀ t x, ((fiber c.e t x).card : ℝ) ≤ (2 : ℝ)^((1-γ) * (t.card : ℝ)))
    (t : Finset ι) :
    c.entropy t ≤ (t.card : ℝ) * ((1-γ) * Real.log 2) := by
  have two : (0 : ℝ) < 2 := by norm_num
  let cap := (2 : ℝ)^((1-γ) * (t.card : ℝ))
  have he : Real.log cap = (t.card : ℝ) * ((1-γ) * Real.log 2) := by
    unfold cap
    rw [Real.log_rpow two]
    ring
  rw [← he]
  refine log_bound c.hq c.hq1 (Real.rpow_pos_of_pos two _)
    (fun x => mass c.q c.e t x / c.q x)
    (fun x hx => div_pos (mass_pos c.hq t hx) (c.hq x hx)) ?_
  calc
    _ = ∑ x ∈ c.e, (fun _ => (1 : ℝ)) x * mass c.q c.e t x := by
      refine sum_congr rfl fun x hx => ?_
      rw [mul_div_cancel₀ _ (c.hq x hx).ne', one_mul]
    _ = _ := mass_swap _ _ _ _ _
    _ ≤ ∑ x ∈ c.e, c.q x * cap := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (c.hq x hx).le
      rw [mass, sum_const, nsmul_eq_mul, mul_one]
      exact faces t x
    _ = _ := by rw [← sum_mul, c.hq1, one_mul]

end Collision

section Exponent

variable {n : ℕ} {a B D : ℝ} {u k : ℕ → ℝ}

/-- A simultaneous family of affine lower bounds for the divergence budget.
The layer with index zero is included, so no integer cutoff is needed. -/
theorem tangent (h : CutBounds n a B u k)
    (budget : ∀ j ≤ n, (j : ℝ) * D ≤ j * u j + 2 * (k 0 - k j))
    (j : ℕ) (hj : j ≤ n) (v : ℝ) (hv : D-a ≤ v) :
    j * (a + v - u j) ≤ 2 * (k 0 - k j) * Real.exp ((v - (D-a))/a) := by
  let c := D-a
  have line (x : ℝ) : x + a ≤ a * Real.exp (x/a) := by
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/a)) h.positive.le
    rwa [mul_add, mul_div_cancel₀ _ h.positive.ne', mul_one] at hl
  have exp_ge {x : ℝ} (hx : c ≤ x) : 1 ≤ Real.exp ((x-c)/a) :=
    Real.one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr hx) h.positive.le)
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    have H : j < n := hj
    have hj' : (0 : ℝ) ≤ (↑(j+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    change _ ≤ _ * Real.exp ((v-c)/a)
    rcases le_total (u (j+1)) c with hl | hh
    · have localBound : a + v - u (j+1) ≤ (D-u (j+1)) * Real.exp ((v-c)/a) := by
        have hb := mul_le_mul_of_nonneg_left (exp_ge hv) (sub_nonneg.mpr hl)
        have he := line (v-c)
        unfold c at *
        linarith only [hb, he]
      refine (mul_le_mul_of_nonneg_left localBound hj').trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [budget (j+1) hj]) (Real.exp_pos _).le
    · have high : (↑(j+1 : ℕ) : ℝ) * a ≤
          2 * (k 0 - k (j+1)) * Real.exp ((u (j+1)-c)/a) := by
        have hs := ih (by omega) (u (j+1)) hh
        have hd := sub_nonneg.mpr (h.decrease j H)
        have hk := mul_le_mul_of_nonneg_left (exp_ge hh) hd
        rw [Nat.cast_succ]
        change _ ≤ _ * Real.exp ((u (j+1)-c)/a) at hs
        linarith only [hs, hd, hk, h.step j H]
      have hv' : a + v - u (j+1) ≤ a * Real.exp ((v - u (j+1))/a) := by
        linarith only [line (v-u (j+1))]
      refine (mul_le_mul_of_nonneg_left hv' hj').trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right high (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- B is the entropy cap, D the lower slope of the collision budget.
The maximizing comparison uses the larger of D-a and B. -/
def endpoint (a B D : ℝ) : ℝ :=
  let v := max (D-a) B
  max (coefficient a B) ((a + v - B) / (2 * Real.exp ((v - (D-a))/a)))

theorem finite_rate (h : CutBounds n a B u k)
    (budget : ∀ j ≤ n, (j : ℝ) * D ≤ j * u j + 2 * (k 0 - k j)) :
    endpoint a B D * n ≤ k 0 := by
  let v := max (D-a) B
  have ht := tangent h budget n le_rfl v (le_max_left _ _)
  have ent := mul_le_mul_of_nonneg_left (h.entropy n le_rfl).2
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have err := mul_nonneg (h.kl n le_rfl) (Real.exp_pos ((v - (D-a))/a)).le
  unfold endpoint
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg n), max_le_iff]
  refine ⟨h.direct, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [ht, ent, err]

theorem endpoint_scale (a B D z : ℝ) (hz : 0 < z) :
    endpoint (a*z) (B*z) (D*z) = endpoint a B D * z := by
  simp only [endpoint, coefficient_mul _ _ _ hz, ← sub_mul,
    ← max_mul_of_nonneg _ _ hz.le, ← add_mul, mul_div_mul_right _ _ hz.ne']
  rw [max_mul_of_nonneg _ _ hz.le, div_mul_eq_mul_div]

end Exponent

omit [DecidableEq ι] in
/-- Convert the face counts into the normalized fair-bit tests of Section 3
of the random reveal paper. -/
theorem fair_test {e : Finset (ι → Bool)} {γ : ℝ}
    (faces : ∀ t x, ((fiber e t x).card : ℝ) ≤ (2 : ℝ)^((1-γ) * (t.card : ℝ)))
    (t : Finset ι) (x : ι → Bool) :
    (∑ y ∈ fiber e t x, ∏ i ∈ t, fair (y i)) ≤ ((2 : ℝ)^(-γ)) ^ t.card := by
  have two : (0 : ℝ) < 2 := by norm_num
  simp only [fair, prod_const, sum_const, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv]
  rw [div_le_iff₀ (pow_pos two _), ← Real.rpow_mul_natCast two.le]
  refine (faces t x).trans_eq ?_
  rw [show (1-γ) * (t.card : ℝ) = -γ * t.card + t.card by ring, Real.rpow_add two,
    Real.rpow_natCast]

/-- Both bounds of Proposition 3.1 in bits, on a finite cube.
The input p is the actual fully supported table, e is any event, and the
single-site hypothesis is conditional on every other coordinate. -/
theorem binary_section_bound [Fintype ι] {p : (ι → Bool) → ℝ} {e : Finset (ι → Bool)}
    {r γ : ℝ} (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hminor : Minorizes p univ fair (1-r))
    (faces : ∀ t x, ((fiber e t x).card : ℝ) ≤ (2 : ℝ)^((1-γ) * (t.card : ℝ))) :
    (∑ x ∈ e, p x) ≤ (2 : ℝ)^(-(endpoint (bitRate (1-r) γ) (1-γ) (1 - bits (1+r^2)) *
      Fintype.card ι)) := by
  have two : (0 : ℝ) < 2 := by norm_num
  by_cases hE : 0 < ∑ x ∈ e, p x
  · have hd := sub_pos.mpr hr'
    have hd' : 1-r ≤ 1 := by linarith only [hr]
    have hpos := Real.rpow_pos_of_pos two (-γ)
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hg)
    obtain ⟨hη,hη'⟩ := mixture_bounds hd hd' hpos hlt
    have hp' : ∀ x ∈ (univ : Finset (ι → Bool)), 0 < p x := fun x _ => hp x
    let c := conditioned hp' h1 (subset_univ e) hE
    have hm : Minorizes c.p c.s fair (1-r) := hminor
    have raw := c.sections hm fair_total hd.le hη hη' (fair_test faces) univ
    rw [Fintype.card_bool, Nat.cast_ofNat] at raw
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have sharp : SectionBounds univ _ ((1-γ) * Real.log 2) c.entropy c.kl :=
      ⟨raw.positive, mul_nonneg (sub_nonneg.mpr hg') hl.le,
        fun t _ => ⟨c.entropy_nonneg t, face_entropy c faces t⟩,
        raw.kl, raw.decrease, raw.step⟩
    have bound := finite_rate (D := Real.log 2 - Real.log (1+r^2))
        sharp.average.normalize (by
      intro j hj
      have heq : (j : ℝ) * (layer univ c.entropy j / j) = layer univ c.entropy j := by
        rcases Nat.eq_zero_or_pos j with hzero | hpos'
        · subst j
          have e0 := raw.average.entropy 0 hj
          simp only [Nat.cast_zero, zero_mul] at e0 ⊢
          exact le_antisymm e0.1 e0.2
        exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hpos').ne'
      rw [heq]
      exact layer_budget c hm hj)
    have hcost : c.kl ∅ = -Real.log (∑ x ∈ e, p x) := conditioned_cost hp' h1 _ hE
    rw [layer_zero, hcost, card_univ] at bound
    rw [Real.rpow_def_of_pos two]
    refine (Real.exp_log hE).symm.le.trans (Real.exp_le_exp.mpr ?_)
    rw [show Real.log 2 * -(endpoint (bitRate (1-r) γ) (1-γ) (1 - bits (1+r^2)) * Fintype.card ι)
        = -(endpoint (bitRate (1-r) γ) (1-γ) (1 - bits (1+r^2)) * Real.log 2 * Fintype.card ι)
        by ring, ← endpoint_scale _ _ _ _ hl, bitRate_mul,
        sub_mul (1 : ℝ) (bits (1+r^2)), one_mul, bits_mul]
    unfold rate
    linarith only [bound]
  exact (not_lt.mp hE).trans (Real.rpow_pos_of_pos two _).le

end BinaryTransition
