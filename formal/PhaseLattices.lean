import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase lattices in the drifting-order problem

The lattice in Section 5 has a frequency coordinate and one integer for each
active cost. We use reduction modulo an integer just above the diameter in
units of the shortest length. This gives the packing bound without a
choice of basis for the image lattice or any volume normalization.
-/

noncomputable section

open Filter
open scoped Topology

namespace PhaseLattices

/-- The value at none is the frequency h. The value at some i is nᵢ. -/
abbrev Point (ι : Type*) := Option ι → ℤ

variable {ι : Type*} [Fintype ι]

/-- Squared length, with A the coefficient of h² and D the active intensities. -/
def energy (A : ℝ) (e D : ι → ℝ) (v : Point ι) : ℝ :=
  A * (v none : ℝ)^2 +
    ∑ i, D i * ((v none : ℝ) * e i - (v (some i) : ℝ))^2

/-- A lower bound for the squared shortest length, not a chosen minimizer. -/
def Separated (A : ℝ) (e D : ι → ℝ) (L : ℝ) : Prop :=
  ∀ v : Point ι, v ≠ 0 → L ≤ energy A e D v

variable {A L R c B : ℝ} {e D : ι → ℝ}

theorem energy_nonneg (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i) (v : Point ι) :
    0 ≤ energy A e D v := by
  exact add_nonneg (mul_nonneg hA (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hD i) (sq_nonneg _))

private theorem scale_energy (A : ℝ) (e D : ι → ℝ) (q : ℕ) (v : Point ι) :
    energy A e D (fun i => (q : ℤ) * v i) = (q : ℝ)^2 * energy A e D v := by
  simp only [energy, Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by ring) ?_
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sub_energy (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i) (v w : Point ι) :
    energy A e D (v - w) ≤ 2 * energy A e D v + 2 * energy A e D w := by
  have aux (x y t : ℝ) (ht : 0 ≤ t) :
      t * (x-y)^2 ≤ 2 * (t*x^2) + 2 * (t*y^2) := by
    linarith only [mul_nonneg ht (sq_nonneg (x+y))]
  simp only [energy, Pi.sub_apply, Int.cast_sub, mul_add, Finset.mul_sum]
  rw [add_add_add_comm (2 * (A * _)) _ (2 * (A * _)), ← Finset.sum_add_distrib]
  refine add_le_add (aux _ _ _ hA) (Finset.sum_le_sum fun i _ => ?_)
  rw [show ((v none : ℝ) - w none) * e i - ((v (some i) : ℝ) - w (some i)) =
      ((v none : ℝ) * e i - v (some i)) - ((w none : ℝ) * e i - w (some i)) by ring]
  exact aux _ _ _ (hD i)

/-- A coordinatewise congruence forces equality inside any ball whose diameter
is strictly smaller than q times the shortest length. -/
theorem residue_injective (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hsep : Separated A e D L) {q : ℕ} (hdiam : 4 * R^2 < (q : ℝ)^2 * L)
    {v w : Point ι} (hv : energy A e D v ≤ R^2) (hw : energy A e D w ≤ R^2)
    (hres : ∀ i, (v i : ZMod q) = (w i : ZMod q)) : v = w := by
  have hdvd (i : Option ι) : (q : ℤ) ∣ v i - w i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hres i).symm
  choose u hu using hdvd
  have hu' : v - w = fun i => (q : ℤ) * u i := funext hu
  by_contra hne
  have hu0 : u ≠ 0 := by
    intro hz
    apply hne
    apply sub_eq_zero.mp
    rw [hu', hz]
    funext i
    simp
  have hlo : (q : ℝ)^2 * L ≤ energy A e D (v - w) := by
    rw [hu', scale_energy]
    exact mul_le_mul_of_nonneg_left (hsep u hu0) (sq_nonneg _)
  linarith only [hdiam, hlo, sub_energy (e := e) hA hD v w, hv, hw]

/-- Exact packing estimate in dimension 1 + the number of active costs.
The bound is uniform over all finite selections from the closed ball. -/
theorem packing (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hR : 0 ≤ R)
    (s : Finset (Point ι)) (hs : ∀ v ∈ s, energy A e D v ≤ R^2) :
    (s.card : ℝ) ≤ (1 + 2 * R / Real.sqrt L) ^ (Fintype.card ι + 1) := by
  classical
  let q := ⌊2 * R / Real.sqrt L⌋₊ + 1
  haveI : NeZero q := ⟨Nat.succ_ne_zero _⟩
  have hq : 2 * R / Real.sqrt L < q := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * R / Real.sqrt L)
  have hdiam : 4 * R^2 < (q : ℝ)^2 * L := by
    have h := (div_lt_iff₀ (Real.sqrt_pos.mpr hL)).mp hq
    have hsquare := pow_lt_pow_left₀ h (by positivity) (show (2 : ℕ) ≠ 0 by decide)
    rw [mul_pow (q : ℝ), Real.sq_sqrt hL.le] at hsquare
    linarith only [hsquare]
  let red : Point ι → Option ι → ZMod q := fun v i => v i
  have hinj : Set.InjOn red ↑s := by
    intro v hv w hw heq
    exact residue_injective hA hD hsep hdiam (hs v hv) (hs w hw) (congrFun heq)
  have hcard : s.card ≤ q ^ (Fintype.card ι + 1) := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_option] using
      (Finset.card_le_univ (s.image red))
  have hu : (q : ℝ) ≤ 1 + 2 * R / Real.sqrt L := by
    simp only [q, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  exact (show (s.card : ℝ) ≤ (q : ℝ) ^ (Fintype.card ι + 1) by exact_mod_cast hcard).trans
    (pow_le_pow_left₀ (by positivity) hu _)

/-- Cut off by squared length. A cutoff of zero gives the entire Gaussian. -/
def tail (A : ℝ) (e D : ι → ℝ) (c B : ℝ) (v : Point ι) : ℝ :=
  if B ≤ energy A e D v then Real.exp (-c * energy A e D v) else 0

/-- The constant in the tail bound depends only on dimension and decay. -/
def shellConstant (b : ℕ) (c : ℝ) : ℝ :=
  Real.exp (c/2) * ∑' k : ℕ, (k : ℝ)^b * Real.exp (-(c/2) * k)

theorem shellConstant_nonneg (b : ℕ) (c : ℝ) : 0 ≤ shellConstant b c := by
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity)

private theorem tail_nonneg (A : ℝ) (e D : ι → ℝ) (c B : ℝ) :
    0 ≤ tail A e D c B := by
  intro v
  unfold tail
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private def shell (A : ℝ) (e D : ι → ℝ) (v : Point ι) : ℕ :=
  ⌊energy A e D v⌋₊ + 1

private theorem shell_bound (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hc : 0 < c) (B : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (s : Finset (Point ι)) (hs : ∀ v ∈ s, shell A e D v = k) :
    ∑ v ∈ s, tail A e D c B v ≤
      Real.exp (-(c/2)*B) * (1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * Real.exp (c/2) *
      ((k : ℝ)^(Fintype.card ι + 1) * Real.exp (-(c/2)*k)) := by
  let b := Fintype.card ι + 1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr (v : Point ι) (hv : v ∈ s) : energy A e D v ≤ (k : ℝ)^2 := by
    have h : energy A e D v < k := by
      rw [← hs v hv]
      simpa only [shell, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (energy A e D v)
    exact h.le.trans (by nlinarith only [hk'])
  have hcard : (s.card : ℝ) ≤ (1 + 2 / Real.sqrt L)^b * (k : ℝ)^b := by
    rw [← mul_pow]
    refine (packing hA hD hL hsep (by positivity) s hr).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add_left hk' _
  let weight := Real.exp (-(c/2)*B) * Real.exp (c/2) * Real.exp (-(c/2)*k)
  have hw (v : Point ι) (hv : v ∈ s) : tail A e D c B v ≤ weight := by
    unfold tail weight
    split
    next hB =>
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : (k : ℝ) ≤ energy A e D v + 1 := by
        rw [← hs v hv]
        simp only [shell, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (Nat.floor_le (energy_nonneg hA hD v)) 1
      nlinarith only [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_left hB hc.le]
    next => positivity
  calc
    ∑ v ∈ s, tail A e D c B v ≤ ∑ _v ∈ s, weight := Finset.sum_le_sum hw
    _ = (s.card : ℝ) * weight := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((1 + 2 / Real.sqrt L)^b * (k : ℝ)^b) * weight :=
      mul_le_mul_of_nonneg_right hcard (by unfold weight; positivity)
    _ = _ := by unfold b weight; ring

private theorem finite_tail_bound (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hc : 0 < c) (B : ℝ)
    (s : Finset (Point ι)) :
    ∑ v ∈ s, tail A e D c B v ≤ Real.exp (-(c/2)*B) *
      ((1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c) := by
  classical
  let t := s.image (shell A e D)
  let b := Fintype.card ι + 1
  let K := Real.exp (-(c/2)*B) * (1 + 2 / Real.sqrt L)^b * Real.exp (c/2)
  let g := fun k : ℕ => (k : ℝ)^b * Real.exp (-(c/2) * k)
  have hmap (v : Point ι) (hv : v ∈ s) : shell A e D v ∈ t := Finset.mem_image_of_mem _ hv
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ t, K * g k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : 1 ≤ k := by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
        exact Nat.succ_pos _
      exact shell_bound hA hD hL hsep hc B hk' _ (fun v hv => (Finset.mem_filter.mp hv).2)
    _ = K * ∑ k ∈ t, g k := by rw [Finset.mul_sum]
    _ ≤ K * ∑' k, g k := by
      apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
      exact (Real.summable_pow_mul_exp_neg_nat_mul b (half_pos hc)).sum_le_tsum t
        (fun _ _ => by positivity)
    _ = _ := by unfold K g b shellConstant; ring

/-- Summability and a uniform exponential cutoff estimate for the actual lattice.
All dependence on its coefficients factors through L. -/
theorem gaussian_tail (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hc : 0 < c) (B : ℝ) :
    Summable (tail A e D c B) ∧
    ∑' v, tail A e D c B v ≤ Real.exp (-(c/2)*B) *
      ((1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c) := by
  have h := finite_tail_bound hA hD hL hsep hc B
  exact ⟨summable_of_sum_le (tail_nonneg A e D c B) h, Real.tsum_le_of_sum_le
    (tail_nonneg A e D c B) h⟩

/-- The Gaussian sum including the origin, with no cutoff. -/
theorem gaussian_bound (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hc : 0 < c) :
    Summable (fun v => Real.exp (-c * energy A e D v)) ∧
    ∑' v, Real.exp (-c * energy A e D v) ≤
      (1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c := by
  have h : tail A e D c 0 = (fun v => Real.exp (-c * energy A e D v)) := by
    funext v
    exact if_pos (energy_nonneg hA hD v)
  simpa only [h, mul_zero, Real.exp_zero, one_mul] using
    gaussian_tail hA hD hL hsep hc 0

/-- With a positive lower bound on the squared minimum, the tails go to zero
even if all lattice coefficients change with the cutoff. -/
theorem tail_tendsto_zero {κ : Type*} {l : Filter κ} {a T : κ → ℝ} {x d : κ → ι → ℝ}
    (hA : ∀ j, 0 ≤ a j) (hD : ∀ j i, 0 ≤ d j i)
    (hL : 0 < L) (hsep : ∀ᶠ j in l, Separated (a j) (x j) (d j) L)
    (hc : 0 < c) (ht : Tendsto T l atTop) :
    Tendsto (fun j => ∑' v, tail (a j) (x j) (d j) c (T j) v) l (𝓝 0) := by
  let K := (1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c
  have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc)))
  have hup : Tendsto (fun j => Real.exp (-(c/2) * T j) * K) l (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using he.mul_const K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun j => tsum_nonneg (tail_nonneg _ _ _ _ _)
  · exact hsep.mono fun j hj => (gaussian_tail (hA j) (hD j) hL hj hc (T j)).2

private theorem split_origin (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hc : 0 < c) :
    ∑' v, Real.exp (-c * energy A e D v) = 1 + ∑' v, tail A e D c L v := by
  classical
  rw [(gaussian_bound hA hD hL hsep hc).1.tsum_eq_add_tsum_ite 0]
  refine congrArg₂ (· + ·) (by simp [energy]) (tsum_congr fun v => ?_)
  by_cases hv : v = 0
  · simp [hv, tail, energy, not_le.mpr hL]
  · simp only [tail, if_neg hv, if_pos (hsep v hv)]

/-- The full sum tends to one as the squared minimum tends to infinity.
No shortest vector or fixed sequence of lattices is selected. -/
theorem gaussian_tendsto_one {κ : Type*} {l : Filter κ} {a m : κ → ℝ} {x d : κ → ι → ℝ}
    (hA : ∀ j, 0 ≤ a j) (hD : ∀ j i, 0 ≤ d j i)
    (hsep : ∀ᶠ j in l, Separated (a j) (x j) (d j) (m j))
    (hc : 0 < c) (hm : Tendsto m l atTop) :
    Tendsto (fun j => ∑' v, Real.exp (-c * energy (a j) (x j) (d j) v)) l (𝓝 1) := by
  have hgood := hsep.and (hm.eventually (eventually_ge_atTop (1 : ℝ)))
  have hfixed : ∀ᶠ j in l, Separated (a j) (x j) (d j) 1 :=
    hgood.mono fun _ hj v hv => hj.2.trans (hj.1 v hv)
  have ht := (tail_tendsto_zero hA hD zero_lt_one hfixed hc hm).const_add 1
  rw [add_zero] at ht
  exact ht.congr' (hgood.mono fun j hj =>
    (split_origin (hA j) (hD j) (zero_lt_one.trans_le hj.2) hj.1 hc).symm)

/-- Changing the frequency coefficient from A to A/t preserves the stated
fraction of every squared length, including zero. -/
theorem compare_energy {t : ℝ} (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i) (v : Point ι) :
    min 1 (1/t) * energy A e D v ≤ energy (A/t) e D v := by
  unfold energy
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (1/t) * (A * (v none : ℝ)^2) := mul_le_mul_of_nonneg_right
        (min_le_right _ _) (mul_nonneg hA (sq_nonneg _))
      _ = _ := by ring
  · exact mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ => mul_nonneg (hD i) (sq_nonneg _)) (min_le_left _ _)

private theorem sep_shift {t : ℝ} (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (ht : 0 < t) :
    Separated (A/t) e D (L / (1 + Real.sqrt t)^2) := by
  have h₁ : 1 ≤ (1 + Real.sqrt t)^2 := by nlinarith [Real.sqrt_nonneg t]
  have h₂ : t ≤ (1 + Real.sqrt t)^2 := by
    nlinarith only [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  have h : 1/(1 + Real.sqrt t)^2 ≤ min 1 (1/t) :=
    le_min ((div_le_one (by positivity)).mpr h₁) (one_div_le_one_div_of_le ht h₂)
  intro v hv
  calc
    _ = 1 / (1 + Real.sqrt t)^2 * L := by ring
    _ ≤ min 1 (1/t) * energy A e D v :=
      mul_le_mul h (hsep v hv) hL.le (by positivity)
    _ ≤ _ := compare_energy hA hD v

/-- The exponent in the growth estimate is exactly the lattice dimension.
Here t is αu/s, where the shifted window is u = s + i in the application. -/
theorem gaussian_growth {t : ℝ} (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated A e D L) (hc : 0 < c) (ht : 0 < t) :
    Summable (fun v => Real.exp (-c * energy (A/t) e D v)) ∧
    ∑' v, Real.exp (-c * energy (A/t) e D v) ≤
      ((1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c) *
        (1 + Real.sqrt t)^(Fintype.card ι + 1) := by
  have hs := sep_shift hA hD hL hsep ht
  obtain ⟨hsum, hb⟩ := gaussian_bound (div_nonneg hA ht.le) hD (by positivity) hs hc
  refine ⟨hsum, hb.trans ?_⟩
  rw [Real.sqrt_div hL.le, Real.sqrt_sq (by positivity), div_div_eq_mul_div]
  rw [mul_right_comm _ (shellConstant _ _), ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (shellConstant_nonneg _ _)
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul 1, one_mul, div_mul_eq_mul_div]
  exact add_le_add_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) _

private theorem frequency_change {α s u H : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hu : 0 < u) (hH : 0 < H) : α / (s * H) / (α * u / s) = 1 / (u * H) := by
  field_simp

/-- The manuscript's two coefficients with H = log² r.
Taking u = s + i includes every real i ≥ 0. -/
theorem shifted_window {α s u H : ℝ} (hα : 0 < α) (hs : 0 < s) (hu : 0 < u) (hH : 0 < H)
    (hD : ∀ i, 0 ≤ D i) (hL : 0 < L) (hsep : Separated (α / (s * H)) e D L) (hc : 0 < c) :
    Summable (fun v => Real.exp (-c * energy (1 / (u * H)) e D v)) ∧
    ∑' v, Real.exp (-c * energy (1 / (u * H)) e D v) ≤
      ((1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c) *
        (1 + Real.sqrt (α * u / s))^(Fintype.card ι + 1) := by
  rw [← frequency_change hα hs hu hH]
  exact gaussian_growth (by positivity) hD hL hsep hc (by positivity)

/-- An explicit uniform error estimate on the full range 0 < u ≤ C s / α.
The bound on the nonconstant part is independent of u. -/
theorem uniform_window {α s u H C : ℝ} (hα : 0 < α) (hs : 0 < s) (hu : 0 < u) (hH : 0 < H)
    (hrange : u ≤ C * s / α) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : Separated (α / (s * H)) e D L) (hc : 0 < c) :
    let M := min 1 (1/C) * L
    let S := ∑' v, Real.exp (-c * energy (1 / (u * H)) e D v)
    0 ≤ S - 1 ∧ S - 1 ≤ Real.exp (-(c/2)*M) *
      ((1 + 2 / Real.sqrt M)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c) := by
  let t := α * u / s
  have ht : 0 < t := by unfold t; positivity
  have htC : t ≤ C := by
    apply (div_le_iff₀ hs).mpr
    rw [mul_comm α]
    exact (le_div_iff₀ hα).mp hrange
  have hC := ht.trans_le htC
  let M := min 1 (1/C) * L
  have hM : 0 < M := by unfold M; positivity
  have hnew : Separated (1 / (u * H)) e D M := by
    rw [← frequency_change hα hs hu hH]
    intro v hv
    have hmin : min 1 (1/C) ≤ min 1 (1/t) :=
      min_le_min le_rfl (one_div_le_one_div_of_le ht htC)
    exact (mul_le_mul hmin (hsep v hv) hL.le (by positivity)).trans
      (compare_energy (by positivity) hD v)
  dsimp only
  rw [split_origin (by positivity) hD hM hnew hc, add_sub_cancel_left]
  exact ⟨tsum_nonneg (tail_nonneg _ _ _ _ _), (gaussian_tail (by positivity) hD hM hnew hc M).2⟩

end PhaseLattices
