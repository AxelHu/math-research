import GaussianPins.FibreCost.Consequence

/-!
The three pairs of Theorem 1.2 with one set of directions, including the
uniform interval in the support of the first pair and the slicing conclusions
for all six systems. The two one-translation switches are separate witnesses.
-/
noncomputable section

namespace ExactPins

/-- First nonempty window, with equality allowed at either end. -/
theorem window_nonempty {n : ℕ} : (∃ M, Admissible n M) ↔ 53 ≤ n := by
  constructor
  · rintro ⟨M, hn, hl, hu⟩
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp (hl.trans hu)
    omega
  · intro hn
    exact ⟨5^(n+15), by omega, le_rfl, Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem window_53 {M : ℕ} : Admissible 53 M ↔ M = 5^68 := by
  change (19 ≤ 53 ∧ 5^68 ≤ M ∧ M ≤ 5^68) ↔ _
  exact ⟨fun h => le_antisymm h.2.2 h.2.1, fun h => ⟨by decide, h.ge, h.le⟩⟩

/-- The scale condition for a fixed ratio, without a uniform slack. -/
theorem scaled_window {p q k : ℕ} :
    Admissible (q*k) (5^(p*k)) ↔ 15 ≤ (p-q)*k ∧ 38 ≤ (2*q-p)*k := by
  unfold Admissible
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 5),
    Nat.pow_le_pow_iff_right (by decide : 1 < 5), Nat.sub_mul, Nat.sub_mul,
    Nat.mul_assoc 2 q k]
  omega

/-- Optimal uniform threshold for this window, not a nonexistence statement
about systems built in other ways. -/
theorem uniform_window {k : ℕ} :
    (∀ p q : ℕ, q < p → p < 2*q → Admissible (q*k) (5^(p*k))) ↔ 38 ≤ k := by
  constructor
  · intro h
    have h₁ := (scaled_window.mp (h 3 2 (by decide) (by decide))).2
    simpa using h₁
  · exact fun hk _ _ h₁ h₂ => rational_window h₁ h₂ hk

end ExactPins

namespace FibreCost

open GaussianPins GaussianPins.Thin ExactPins OnePin MeasureTheory Measure Set
open scoped NNReal ENNReal

/-- A null shadow carries the entire projected law. -/
theorem singular_of_null_image {M : ℕ} [NeZero M] (S : System M) (v : Circle)
    (h : volume (project v '' S.attractor) = 0) :
    S.natural.map (project v) ⟂ₘ volume := by
  rw [S.projected_law v]
  have hm := (S.compact.image (continuous_project v)).measurableSet
  refine Measure.MutuallySingular.mk (s := (project v '' S.attractor)ᶜ) ?_ h (by simp)
  rw [Measure.map_apply ((continuous_project v).comp S.code_continuous).measurable hm.compl]
  have he : (project v ∘ S.code) ⁻¹' (project v '' S.attractor)ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact hx ⟨S.code x, ⟨x, rfl⟩, rfl⟩
  rw [he, measure_empty]

/-- The matched pair, with the width chosen before the direction. -/
def UniformPair (G : Set Circle) (z : ℂ) (M : ℕ) (s : ℝ≥0) : Prop :=
  ∃ (r : ℝ) (u : Circle) (d e : Fin M → ℂ) (A B : Set ℂ) (μ ν : Measure ℂ),
    0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧
    (∀ i, lattice (d i)) ∧ (∀ i, lattice (e i)) ∧ lattice z ∧
    z⁻¹ = (r : ℂ) * (u : ℂ) ∧ Regular r u s d A μ ∧ Regular r u s e B ν ∧
    (∀ v ∈ G, volume (project v '' A) = 0 ∧
      μ.map (project v) ⟂ₘ volume ∧ ν.map (project v) ⟂ₘ volume) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ v : Circle, ∃ x y : ℝ, c ≤ y - x ∧
      Icc x y ⊆ project v '' B ∩ (ν.map (project v)).support) ∧
    OnDirections s G A ∧ OnDirections s G B ∧ PositiveSlices s G B

theorem uniform_pair (p : Plan) {s : ℝ≥0} (hs : 1 < s) (he : p.N^(s : ℝ) = p.size) :
    UniformPair directions p.b p.size s := by
  letI : NeZero p.size := ⟨(zero_lt_one.trans p.size_two).ne'⟩
  let D := p.sys false
  let L := p.sys true
  have hD := D.regular (zero_lt_one.trans hs) he (p.spaced false) p.size_two
  have hL := L.regular (zero_lt_one.trans hs) he (p.spaced true) p.size_two
  have hproj (v : Circle) (hv : v ∈ directions) :
      volume (project v '' D.attractor) = 0 ∧
      D.natural.map (project v) ⟂ₘ volume ∧ L.natural.map (project v) ⟂ₘ volume := by
    have h := mem_iInter.mp hv.1 p
    exact ⟨p.null h, singular_of_null_image D v (p.null h), p.singular h⟩
  have hc : OnDirections s directions L.attractor :=
    fun v hv => critical_projection hs hL (hproj v hv).2.2
  have hm : 0 < (p.m : ℝ) := by
    exact_mod_cast (show 0 < p.m by have := p.m_two; omega)
  have hw : ∀ v : Circle, ∃ x y : ℝ, denom * (p.m : ℝ) ≤ y - x ∧
      Icc x y ⊆ project v '' L.attractor ∩ (L.natural.map (project v)).support := by
    intro v
    obtain ⟨c, h⟩ := p.interval v
    exact ⟨_, _, le_of_eq (by ring), h⟩
  refine ⟨D.N⁻¹, D.unit⁻¹, D.digit, L.digit, D.attractor, L.attractor, D.natural, L.natural,
    inv_pos.mpr D.pos, D.small, D.rotation_dense p.rot, p.digit_lattice false,
    p.digit_lattice true, p.lat, D.linear_part, hD, hL, hproj,
    ⟨_, mul_pos denom_pos hm, hw⟩, ?_, hc, interval_slices ?_ hc⟩
  · exact fun v hv => critical_projection hs hD (hproj v hv).2.1
  · refine ⟨_, mul_pos denom_pos hm, fun v => ?_⟩
    obtain ⟨x, y, hxy, h⟩ := hw v
    exact ⟨x, y, hxy, h.trans inter_subset_left⟩

/-- All conclusions of Theorem 1.2 and the critical estimate of Section 7. -/
def AllPairs (G : Set Circle) (z : ℂ) (M : ℕ) (s : ℝ≥0) : Prop :=
  UniformPair G z M s ∧
  Switch G z M s
    (fun K => (∀ v ∈ G, volume (project v '' K) = 0) ∧ OnDirections s G K)
    (fun L => FullLength L ∧ OnDirections s G L) ∧
  Switch G z M s
    (fun K => (∀ v ∈ G, interior (project v '' K) = ∅) ∧ OnDirections s G K)
    (fun L => FullInterval L ∧ OnDirections s G L ∧ PositiveSlices s G L)

theorem prescribed {n M : ℕ} (h : Admissible n M) :
    ∃ s : ℝ≥0, 1 < s ∧ s < 2 ∧ (s : ℝ) = Real.log M / Real.log ((5 : ℝ)^n) ∧
      AllPairs directions (baseOf n) M s := by
  obtain ⟨s, hl, hu, he, _, hlen, hint⟩ := OnePin.cardinal h
  refine ⟨s, hl, hu, he, ?_, lift_switch hl hlen, interval_pair hl hint⟩
  obtain ⟨f, hb, hn, hm⟩ := canonical_family h
  have hn' : 1 < (5 : ℝ)^n := one_lt_pow₀ (by norm_num) (by have := h.1; omega)
  have hm' : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M from lt_of_lt_of_le (by positivity) h.2.1)
  have hp : f.p.N^(s : ℝ) = f.p.size := by
    rw [hn, hm, Real.rpow_def_of_pos (zero_lt_one.trans hn'), he,
      mul_div_cancel₀ _ (Real.log_pos hn').ne', Real.exp_log hm']
  simpa only [hb, hm] using uniform_pair f.p hl hp

theorem exact_all_pairs :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ n M : ℕ,
      19 ≤ n → 5^(n+15) ≤ M → M ≤ 5^(2*(n-19)) →
      ∃ s : ℝ≥0, 1 < s ∧ s < 2 ∧ (s : ℝ) = Real.log M / Real.log ((5 : ℝ)^n) ∧
        AllPairs G ((⟨3,4⟩ : ℂ)^n) M s :=
  ⟨directions, residual.1, residual.2, fun _ _ ht hl hu => prescribed ⟨ht, hl, hu⟩⟩

/-- A fixed fraction may admit a smaller multiplier than the uniform choice. -/
theorem at_scale {p q k : ℕ} (h₁ : 15 ≤ (p-q)*k) (h₂ : 38 ≤ (2*q-p)*k) :
    ∃ s : ℝ≥0, 1 < s ∧ s < 2 ∧ (s : ℝ) = (p : ℝ)/q ∧
      AllPairs directions ((⟨3,4⟩ : ℂ)^(q*k)) (5^(p*k)) s := by
  have hw := scaled_window.mpr ⟨h₁, h₂⟩
  have hqk : 0 < q*k := lt_of_lt_of_le (by decide : 0 < 19) hw.1
  obtain ⟨s, hl, hu, he, h⟩ := prescribed hw
  refine ⟨s, hl, hu, ?_, h⟩
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_right hqk)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_left hqk)
  have hl' : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [he, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem rational_all_pairs :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ p q k : ℕ, q < p → p < 2*q → 38 ≤ k →
      ∃ s : ℝ≥0, 1 < s ∧ s < 2 ∧ (s : ℝ) = (p : ℝ)/q ∧
        AllPairs G ((⟨3,4⟩ : ℂ)^(q*k)) (5^(p*k)) s := by
  refine ⟨directions, residual.1, residual.2, ?_⟩
  intro p q k h₁ h₂ hk
  exact (scaled_window.mp (rational_window h₁ h₂ hk)).elim at_scale

end FibreCost
