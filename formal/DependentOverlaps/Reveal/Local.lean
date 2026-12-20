import DependentOverlaps.Reveal.Rows

/-!
The one-step entropy inequality. The identity for a single coordinate
is expanded in finite sums, then the logarithmic comparison is applied to
the product of the one-site conditional marginals.
-/

noncomputable section
namespace DependentOverlaps.Reveal.Comparison
open Finset

variable {ι α : Type*} (c : Comparison ι α)

theorem increment (t u : Finset ι) :
    c.entropy t - c.entropy u + (c.kl u - c.kl t) =
      -∑ x ∈ c.e, c.q x * Real.log (mass c.p c.s u x / mass c.p c.s t x) := by
  unfold entropy kl
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  have pu := (mass_pos c.hp u (c.sub hx)).ne'
  have pt := (mass_pos c.hp t (c.sub hx)).ne'
  have qu := (mass_pos c.hq u hx).ne'
  have qt := (mass_pos c.hq t hx).ne'
  have hq := (c.hq x hx).ne'
  rw [Real.log_div qt hq, Real.log_div qu hq, Real.log_div qu pu, Real.log_div qt pt,
    Real.log_div pu pt]
  ring

variable [DecidableEq ι]

theorem total_increment (t : Finset ι) :
    (∑ i ∈ t, (c.entropy t - c.entropy (t.erase i) + (c.kl (t.erase i) - c.kl t))) =
      -∑ x ∈ c.e, c.q x * Real.log (c.product t x) := by
  simp_rw [c.increment]
  rw [sum_neg_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, product, Real.log_prod]
  intro i _
  exact (div_pos (mass_pos c.hp (t.erase i) (c.sub hx)) (mass_pos c.hp t (c.sub hx))).ne'

theorem local_step (t : Finset ι) {η : ℝ} (hη : 0 < η)
    (hb : ∀ x ∈ c.e, mass (c.product t) c.e t x ≤ η ^ t.card) :
    -Real.log η * t.card ≤
      (∑ i ∈ t, (c.entropy t - c.entropy (t.erase i) + (c.kl (t.erase i) - c.kl t))) -
        c.entropy t := by
  let v (x : ι → α) := mass c.q c.e t x / c.q x * c.product t x
  have hv (x) (hx : x ∈ c.e) : 0 < v x :=
    mul_pos (div_pos (mass_pos c.hq t hx) (c.hq x hx)) (c.product_pos t hx)
  have hs : (∑ x ∈ c.e, c.q x * v x) ≤ η ^ t.card := by
    calc
      _ = ∑ x ∈ c.e, c.product t x * mass c.q c.e t x := by
        refine sum_congr rfl fun x hx => ?_
        unfold v
        rw [← mul_assoc, mul_div_cancel₀ _ (c.hq x hx).ne', mul_comm]
      _ = _ := mass_swap _ _ _ _ _
      _ ≤ ∑ x ∈ c.e, c.q x * η ^ t.card :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hb x hx) (c.hq x hx).le
      _ = _ := by rw [← sum_mul, c.hq1, one_mul]
  have hl := log_bound c.hq c.hq1 (pow_pos hη t.card) v hv hs
  have he : (∑ x ∈ c.e, c.q x * Real.log (v x)) = c.entropy t +
      ∑ x ∈ c.e, c.q x * Real.log (c.product t x) := by
    rw [entropy, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    unfold v
    rw [Real.log_mul (div_pos (mass_pos c.hq t hx) (c.hq x hx)).ne'
      (c.product_pos t hx).ne', mul_add]
  rw [he, Real.log_pow] at hl
  rw [c.total_increment]
  linarith only [hl]

theorem sections [Fintype α] [Nonempty α] [DecidableEq α]
    {q : α → ℝ} {δ r : ℝ} (h : Minorizes c.p c.s q δ) (hq : ∑ b, q b = 1)
    (hd : 0 ≤ δ) (hη : 0 < 1-δ+δ*r) (hη' : 1-δ+δ*r < 1)
    (hs : ∀ t x, (∑ y ∈ fiber c.e t x, ∏ i ∈ t, q (y i)) ≤ r ^ t.card)
    (s : Finset ι) :
    SectionBounds s (-Real.log (1-δ+δ*r)) (Real.log (Fintype.card α)) c.entropy c.kl := by
  refine ⟨neg_pos.mpr (Real.log_neg hη hη'), Real.log_nonneg ?_,
    (fun t _ => ⟨c.entropy_nonneg t, c.entropy_le t⟩), (fun t _ => c.kl_nonneg t),
    (fun _ _ _ _ => c.kl_antitone (erase_subset _ _)), ?_⟩
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  intro t _
  exact c.local_step t hη fun _ hx => c.product_section h hq hd hs t hx

end DependentOverlaps.Reveal.Comparison
