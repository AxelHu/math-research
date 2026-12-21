import SpreadProjections

/-! Simultaneous reverse tests in a finite family of translated grids. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles

variable {Ω Γ H K : Type*} [Fintype Ω] [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (R : Γ → ReverseTree Ω H K J b) (ν μ : Law Ω)

def slots (Γ : Type*) [Fintype Γ] (b : ℕ) : ℝ := Fintype.card Γ * ((b:ℝ)+1)

def tested (bad : ℕ → Ω → Prop) (a u : ℝ) (i : ℕ) (x : Ω) : Prop :=
  ∀ g d, (R g).readCost ν μ i d x ≤ a ∧
    ν.conditional ((R g).cut i d) (fun y => mark (bad i y)) x ≤ u

def fee (bad : ℕ → Ω → Prop) (a u : ℝ) (i : ℕ) (g : Γ)
    (d : Fin (b+1)) (x : Ω) : ℝ :=
  a⁻¹ * (R g).readCost ν μ i d x +
  u⁻¹ * ν.conditional ((R g).cut i d) (fun y => mark (bad i y)) x

omit [Fintype Γ] [Fintype K] in
theorem fee_nonneg (bad : ℕ → Ω → Prop) {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hac : ν.Dominated μ) (i : ℕ) (g : Γ) (d : Fin (b+1)) {x} (hx : 0 < ν.w x) :
    0 ≤ fee R ν μ bad a u i g d x := by
  have hp : 0 ≤ (R g).readCost ν μ i d x := ν.localCost_nonneg μ hac _ _ hx
  rw [fee, Law.conditional, Law.ev_indicator]
  exact add_nonneg (mul_nonneg (by positivity) hp)
    (mul_nonneg (by positivity) (Law.mass_nonneg _ _))

omit [Fintype K] in
theorem missed_charge (bad : ℕ → Ω → Prop) {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hac : ν.Dominated μ) (i : ℕ) {x} (hx : 0 < ν.w x) :
    mark (¬tested R ν μ bad a u i x) ≤
      ∑ g, ∑ d, fee R ν μ bad a u i g d x := by
  have hn (g) (d) (_ : d ∈ univ) := fee_nonneg R ν μ bad ha hu hac i g d hx
  have ht (g) (_ : g ∈ univ) := sum_nonneg (hn g)
  by_cases h : tested R ν μ bad a u i x
  · simpa [mark,h] using sum_nonneg ht
  rw [mark,if_pos h]
  obtain ⟨g,hg⟩ := not_forall.mp h
  obtain ⟨d,hd⟩ := not_forall.mp hg
  apply le_trans _ (single_le_sum ht (mem_univ g))
  apply le_trans _ (single_le_sum (hn g) (mem_univ d))
  have hp : 0 ≤ (R g).readCost ν μ i d x := ν.localCost_nonneg μ hac _ _ hx
  have hq : 0 ≤ ν.conditional ((R g).cut i d) (fun y => mark (bad i y)) x := by
    rw [Law.conditional,Law.ev_indicator]
    exact Law.mass_nonneg _ _
  rw [fee]
  by_cases hh : (R g).readCost ν μ i d x ≤ a
  · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) hp)
    rw [le_inv_mul_iff₀ hu,mul_one]
    exact le_of_not_ge (fun ht => hd ⟨hh,ht⟩)
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hq)
    rw [le_inv_mul_iff₀ ha,mul_one]
    exact le_of_not_ge hh

omit [Fintype Γ] in
theorem grid_charge (bad : ℕ → Ω → Prop) {a u : ℝ} (ha : 0 < a)
    (hac : ν.Dominated μ) (g : Γ) :
    (∑ i ∈ range J, ∑ d, ν.ev (fee R ν μ bad a u i g d)) ≤
      ((b:ℝ)+1) * (a⁻¹ * ν.kl μ + u⁻¹ * ν.tally J bad) := by
  have he (i d) : ν.ev (fee R ν μ bad a u i g d) =
      a⁻¹ * ν.ev ((R g).readCost ν μ i d) +
      u⁻¹ * ν.ev (ν.conditional ((R g).cut i d) (fun y => mark (bad i y))) := by
    unfold fee
    rw [Law.ev_add,Law.ev_scale,Law.ev_scale]
  simp only [he, sum_add_distrib, ← mul_sum]
  rw [(R g).probability_charge]
  unfold Law.tally
  linarith only [mul_le_mul_of_nonneg_left ((R g).all_depths ν μ hac)
    (show 0 ≤ a⁻¹ by positivity)]

theorem all_tests (bad : ℕ → Ω → Prop) {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hac : ν.Dominated μ) :
    ν.tally J (fun i x => ¬ tested R ν μ bad a u i x) ≤
      slots Γ b * (a⁻¹ * ν.kl μ + u⁻¹ * ν.tally J bad) := by
  have hc (i) : ν.mass (fun x => ¬tested R ν μ bad a u i x) ≤
      ∑ g, ∑ d, ν.ev (fee R ν μ bad a u i g d) := by
    have h := ν.ev_mono (fun _ hx => missed_charge R ν μ bad ha hu hac i hx)
    rw [Law.ev_indicator, ν.ev_sum _ (fun g x => ∑ d, fee R ν μ bad a u i g d x)] at h
    simp_rw [ν.ev_sum _ (fun d => fee R ν μ bad a u i _ d)] at h
    exact h
  apply (sum_le_sum (s := range J) (fun i _ => hc i)).trans
  rw [sum_comm]
  apply (sum_le_sum (s := univ) fun g _ => grid_charge R ν μ bad (u := u) ha hac g).trans_eq
  rw [sum_const,nsmul_eq_mul,slots,mul_assoc,card_univ]

end PinnedProfiles
