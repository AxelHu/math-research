import EntropyIncrements.GaussBase

/-!
# Coordinate projections for finite product laws

The alphabets may differ from one coordinate to another. The exchange of two
independent samples outside a block is an involution preserving the product
mass. It gives the testing identity and the intersection rule for projections.
-/

noncomputable section

open Finset

namespace EntropyIncrements.Gauss

variable {I : Type*} [Fintype I] {Ω : I → Type*}

/-- Mass of a full configuration under independent coordinates. -/
def weight (w : ∀ i, Ω i → ℝ) (a : ∀ i, Ω i) : ℝ :=
  ∏ i, w i (a i)

theorem weight_pos {w : ∀ i, Ω i → ℝ} (hw : ∀ i x, 0 < w i x)
    (a : ∀ i, Ω i) : 0 < weight w a :=
  prod_pos fun i _ => hw i (a i)

variable [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem weight_sum {w : ∀ i, Ω i → ℝ} (hsum : ∀ i, ∑ x, w i x = 1) :
    ∑ a, weight w a = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [hsum]

/-- Keep the coordinates in `s` and resample the other coordinates. -/
def proj (w : ∀ i, Ω i → ℝ) (s : Finset I) (f : (∀ i, Ω i) → ℝ) (a : ∀ i, Ω i) : ℝ :=
  ∑ b, weight w b * f (s.piecewise a b)

omit [∀ i, Fintype (Ω i)] in
theorem weight_piecewise_mul (w : ∀ i, Ω i → ℝ) (s : Finset I)
    (a b : ∀ i, Ω i) :
    weight w (s.piecewise a b) * weight w (s.piecewise b a) = weight w a * weight w b := by
  unfold weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [piecewise, hi, mul_comm]

/-- Exchange coordinates outside `s` between two samples. No normalization
or positivity is needed for this identity. -/
theorem weight_exchange (w : ∀ i, Ω i → ℝ) (s : Finset I)
    (F : (∀ i, Ω i) → (∀ i, Ω i) → ℝ) :
    (∑ a, ∑ b, weight w a * weight w b * F (s.piecewise a b) (s.piecewise b a)) =
      ∑ a, ∑ b, weight w a * weight w b * F a b := by
  let swap := fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
    (s.piecewise z.1 z.2, s.piecewise z.2 z.1)
  have hswap : Function.Involutive swap := by
    rintro ⟨a, b⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swap, piecewise, hi]
  let e : ((∀ i, Ω i) × (∀ i, Ω i)) ≃ ((∀ i, Ω i) × (∀ i, Ω i)) :=
    ⟨swap, swap, hswap, hswap⟩
  have hex := e.sum_comp (fun z => weight w z.1 * weight w z.2 * F z.1 z.2)
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, swap, weight_piecewise_mul] using hex

variable {w : ∀ i, Ω i → ℝ}

theorem weight_piecewise (hsum : ∀ i, ∑ x, w i x = 1) (s : Finset I)
    (f : (∀ i, Ω i) → ℝ) :
    (∑ a, ∑ b, weight w a * weight w b * f (s.piecewise a b)) =
      ∑ a, weight w a * f a := by
  refine (weight_exchange w s (fun a _ => f a)).trans ?_
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, ← mul_sum, weight_sum hsum, mul_one]

theorem proj_depends (w : ∀ i, Ω i → ℝ) (s : Finset I) (f : (∀ i, Ω i) → ℝ)
    (a b : ∀ i, Ω i) (hab : ∀ i ∈ s, a i = b i) :
    proj w s f a = proj w s f b := by
  refine sum_congr rfl fun c _ => ?_
  have hz : s.piecewise a c = s.piecewise b c := by
    funext i
    by_cases hi : i ∈ s
    · simp [piecewise, hi, hab i hi]
    · simp [piecewise, hi]
  rw [hz]

/-- Testing against any function determined by the retained coordinates
gives the same integral as testing the original function. -/
theorem proj_test (hsum : ∀ i, ∑ x, w i x = 1) (s : Finset I)
    (f g : (∀ i, Ω i) → ℝ) (hg : ∀ a b, (∀ i ∈ s, a i = b i) → g a = g b) :
    (∑ a, weight w a * proj w s f a * g a) = ∑ a, weight w a * f a * g a := by
  calc
    _ = ∑ a, ∑ b, weight w a * weight w b *
        (f (s.piecewise a b) * g (s.piecewise a b)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [proj, mul_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      have hg' : g (s.piecewise a b) = g a :=
        hg _ _ (fun _ hi => piecewise_eq_of_mem s a b hi)
      rw [hg']
      ring
    _ = ∑ a, weight w a * (f a * g a) := weight_piecewise hsum s (fun a => f a * g a)
    _ = _ := by simp only [mul_assoc]

theorem proj_empty (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (a : ∀ i, Ω i) :
    proj w ∅ f a = ∑ b, weight w b * f b := by
  simp [proj]

theorem proj_univ (hsum : ∀ i, ∑ x, w i x = 1) (f : (∀ i, Ω i) → ℝ) :
    proj w univ f = f := by
  funext a
  simp [proj, ← sum_mul, weight_sum hsum]

theorem proj_inter (hsum : ∀ i, ∑ x, w i x = 1) (s t : Finset I)
    (f : (∀ i, Ω i) → ℝ) :
    proj w s (proj w t f) = proj w (s ∩ t) f := by
  funext a
  refine Eq.trans ?_ (weight_piecewise hsum t (fun z => f ((s ∩ t).piecewise a z)))
  unfold proj
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hz : t.piecewise (s.piecewise a b) c =
      (s ∩ t).piecewise a (t.piecewise b c) := by
    funext i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [piecewise, hs, ht]
  rw [hz, mul_assoc]

end EntropyIncrements.Gauss
