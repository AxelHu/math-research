module

public import OrderedGluing.Results

@[expose] public section

/-!
# Compression to the joint answers

Each fiber contributes its total complex amplitude. Distinct
challenges giving the same full set of answers can interfere.
The compressed mass records the absolute values after summing.
-/

noncomputable section

namespace OrderedPhases.Power.Fibers

variable {X J D : Type} [Fintype X] [Fintype J] [DecidableEq D]
  (L : J → X → D) (μ : Law X) (q : X → Circle)

def key (x : X) (j : J) := L j x

def part (x : X) (d : J → D) : ℂ :=
  if key L x = d then (μ.mass x : ℂ) * q x else 0

def amplitude (d : J → D) : ℂ := ∑ x, part L μ q x d

variable [DecidableEq J] [Fintype D]

def mass : ℝ := ∑ d, ‖amplitude L μ q d‖

theorem nonneg : 0 ≤ mass L μ q := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem le_one : mass L μ q ≤ 1 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun d _ =>
    norm_sum_le Finset.univ (fun x => part L μ q x d)).trans ?_
  rw [Finset.sum_comm]
  simp only [part, apply_ite norm, norm_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.nonneg _), Circle.norm_coe, mul_one,
    μ.total, le_refl]

omit [DecidableEq J] [Fintype D] in
theorem atom (d : J → D) : ‖amplitude L μ q d‖ ≤ value L μ q := by
  let f : J → D → Ball := fun j u => if u = d j then neutral else ⟨0, by simp⟩
  have he : amplitude L μ q d = payoff L μ q f := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : key L x = d
    · have hs : ∀ j, L j x = d j := fun j => congrFun h j
      simp [part, h, f, hs, neutral]
    have hn : ¬ ∀ j, L j x = d j := mt funext h
    obtain ⟨j, hj⟩ := not_forall.mp hn
    have hz : ∏ j, (f j (L j x)).val = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hj])
    rw [part, ite_eq_right h, hz, mul_zero]
  rw [he]
  exact test_le _ _ _ _

theorem number_bound :
    mass L μ q ≤ (Finset.univ.image (key L)).card * value L μ q := by
  have he : ∑ d ∈ Finset.univ.image (key L), ‖amplitude L μ q d‖ = mass L μ q := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro d _ hd
    have hn (x : X) : key L x ≠ d :=
      fun hx => hd (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    simp [amplitude, part, hn]
  rw [← he]
  have h := Finset.sum_le_sum (s := Finset.univ.image (key L))
    (fun d _ => atom L μ q d)
  rwa [Finset.sum_const, nsmul_eq_mul] at h

theorem card_bound : mass L μ q ≤ Fintype.card X * value L μ q := by
  apply (number_bound L μ q).trans
  apply mul_le_mul_of_nonneg_right _ (value_nonneg _ _ _)
  exact_mod_cast (Finset.card_image_le (s := Finset.univ) (f := key L))

end OrderedPhases.Power.Fibers
