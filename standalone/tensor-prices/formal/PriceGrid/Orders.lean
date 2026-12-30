module

public import PriceGrid.Boxes
public import PriceGrid.Abelian

/-!
# Physical placements with ties

The scan uses a strict refinement of the scalar projection. Neither
the physical positions nor the threshold are moved. At each threshold
the contributions of all primary factors at an original site combine
to the cut of the unsplit code.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real

variable {J : Type} [Fintype J] (v : J → ℝ)

def label (j : J) := toLex (v j, Fintype.equivFin J j)

def order (j : J) : ℝ :=
  (Finset.univ.filter fun i => label v i < label v j).card

private theorem order_lt {i j : J} (h : label v i < label v j) : order v i < order v j := by
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · intro e
    exact lt_irrefl (label v i) (Finset.mem_filter.mp
      (e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2

theorem order_injective : Function.Injective (order v) := by
  intro i j he
  rcases lt_trichotomy (label v i) (label v j) with h|h|h
  · exact ((order_lt v h).ne he).elim
  · exact (Fintype.equivFin J).injective (Prod.mk.inj (toLex_inj.mp h)).2
  · exact ((order_lt v h).ne he.symm).elim

theorem order_refines {i j : J} (h : order v i < order v j) : v i ≤ v j := by
  by_contra! he
  exact h.not_ge (order_lt v (Prod.Lex.left _ _ he)).le

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))

def lifted (w : I → ℝ) (j : Fine F) := w j.1

/-- The rank contribution on the right uses the original groups. The
fine order only appears on the left. -/
theorem lattice_cut (n : ℕ) (w : I → ℝ) (t : ℝ) :
    highFree (splitCode F C) (order (lifted F w)) (lattice (Fine F) n)
      (fun z => t < level (n+1) (lifted F w) z) -
    highFree (splitCode F C) (-order (lifted F w)) (lattice (Fine F) n)
      (fun z => t < level (n+1) (lifted F w) z) =
    ∑ o : Box (Fine F) n, cut C (fun i => t < level n (lifted F w) o + w i) := by
  have hh (o : Box (Fine F) n) (i j : Fine F)
      (hi : t < level (n+1) (lifted F w) (lattice _ n i o))
      (hij : order (lifted F w) i < order (lifted F w) j) :
      t < level (n+1) (lifted F w) (lattice _ n j o) := by
    rw [level_shift] at hi ⊢
    exact hi.trans_le (add_le_add_right (order_refines _ hij) _)
  rw [boundary_cut_of_high _ _ (ports F) _ _ (order_injective _) hh]
  simp only [level_shift]
  exact Finset.sum_congr rfl fun o _ =>
    cut_split F C (fun i => t < level n (lifted F w) o + w i)


/-- Contributions of distinct physical levels, counted only once,
regardless of the number of letters at that level. -/
def directionMoment (w : I → ℝ) :=
  ∑ a ∈ Finset.univ.image w, a *
    (log (Nat.card (projected C (fun i => a ≤ w i))) -
     log (Nat.card (projected C (fun i => a < w i))))

private theorem sum_on_subtype {α : Type} [Fintype α] (s : α → Prop)
    (f : α → ℝ) :
    ∑ i : Subtype s, f i.val = ∑ i, if s i then f i else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype s (fun i => if s i then f i else 0)]
  have he : ∀ i : {i // ¬s i}, ¬ s i.val := fun i => i.property
  simp only [he, Subtype.property, ite_true, ite_false, Finset.sum_const_zero, add_zero]

omit [∀ i, Fintype (G i)] in
theorem directionMoment_eq (w : I → ℝ) (u : Fine F → ℝ) (hu : Function.Injective u)
    (h : ∀ i j, u i < u j → lifted F w i ≤ lifted F w j) :
    directionMoment C w = ∑ j, lifted F w j * gain (splitCode F C) u j := by
  have he (s : I → Prop) (hs : ∀ i j : Fine F, s i.1 → u i < u j → s j.1) :
      log (Nat.card (projected C s)) =
        ∑ j : Fine F, if s j.1 then gain (splitCode F C) u j else 0 := by
    rw [← projected_split_card F C s, log_card_projected _ u (ports F) hu _ hs]
    exact sum_on_subtype _ (gain (splitCode F C) u)
  have hd (a : ℝ) :
      a * (log (Nat.card (projected C (fun i => a ≤ w i))) -
         log (Nat.card (projected C (fun i => a < w i)))) =
        ∑ j : Fine F, if a = w j.1 then a * gain (splitCode F C) u j else 0 := by
    rw [he _ (fun i j hi hij => hi.trans (h i j hij)),
      he _ (fun i j hi hij => hi.trans_le (h i j hij)), ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy a (w j.1) with hl|hl|hl
    · simp [hl.le,hl,hl.ne]
    · simp [hl]
    · simp [hl.not_ge, hl.not_gt, hl.ne']
  unfold directionMoment
  simp only [hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finset.mem_image_of_mem w (Finset.mem_univ j.1), lifted]

omit [∀ i, Fintype (G i)] in
theorem lattice_moment_split (n : ℕ) (w : I → ℝ) :
    freeMoment (lattice (Fine F) n) (splitCode F C) (order (lifted F w))
        (level (n+1) (lifted F w)) +
    freeMoment (lattice (Fine F) n) (splitCode F C) (-order (lifted F w))
        (-level (n+1) (lifted F w)) =
    (n : ℝ) ^ Fintype.card (Fine F) * (directionMoment C w + directionMoment C (-w)) := by
  rw [paired_moment_weighted _ _ _ (ports F) (order_injective _) (lifted F w)
    (level n (lifted F w)) _ (level_shift n (lifted F w))]
  simp only [Box, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [directionMoment_eq F C w _ (order_injective _) (fun _ _ h => order_refines _ h),
    directionMoment_eq F C (-w) _ (injective_neg _ (order_injective (lifted F w)))
      (fun _ _ h => neg_le_neg (order_refines (lifted F w) (neg_lt_neg_iff.mp h)))]
  rfl

end PhasePrices.Grid
