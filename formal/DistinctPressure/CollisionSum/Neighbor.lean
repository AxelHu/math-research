import DistinctPressure.CollisionSum.Hamming

/-! A mismatch chooses one neighboring guard. The choice need not be
predetermined and can depend on the entire random record. Each selected
guard can be counted only twice. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {G D J X I A Z : Type*}

def prob [Fintype G] (q : G → ℝ) (E : G → Prop) : ℝ :=
  ∑ g, q g * (if E g then (1 : ℝ) else 0)

lemma cover_bound [Fintype D] [Fintype G] {q : G → ℝ} (hq : ∀ g, 0 ≤ q g)
    (E : G → Prop) (F : D → G → Prop) (h : ∀ g, E g → ∃ i, F i g) :
    prob q E ≤ ∑ i, prob q (F i) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset D))]
  refine sum_le_sum fun g _ => ?_
  by_cases he : E g
  · obtain ⟨i, hi⟩ := h g he
    have hb : ∀ j : D, 0 ≤ q g * (if F j g then (1 : ℝ) else 0) :=
      fun _ => mul_nonneg (hq g) (ite_nonneg zero_le_one le_rfl)
    refine le_trans ?_ (single_le_sum (fun j _ => hb j) (mem_univ i))
    simp [he, hi]
  · simp only [he, if_false, mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hq g) (ite_nonneg zero_le_one le_rfl)

variable [Fintype D]

/-- A selected neighbor, together with its side, recovers the position. -/
lemma selected_count (neighbor : D → Bool → J)
    (hinj : ∀ s, Function.Injective (fun i => neighbor i s)) (choice : D → Bool) :
    Fintype.card D ≤ 2 * (univ.image (fun i => neighbor i (choice i))).card := by
  let S := univ.image (fun i => neighbor i (choice i))
  let f : D → Bool × ↥S := fun i => (choice i,
    ⟨neighbor i (choice i), mem_image_of_mem _ (mem_univ i)⟩)
  have hf : Function.Injective f := by
    intro i j hij
    have hs : choice i = choice j := congrArg Prod.fst hij
    have he : neighbor i (choice i) = neighbor j (choice j) :=
      congrArg (fun z : Bool × ↥S => z.2.1) hij
    rw [hs] at he
    exact hinj _ he
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

variable [Fintype G]

/-- Apply a simultaneous estimate to every fixed set of selected guards.
A choice of side contributes a factor of two per mismatch, regardless
of the number of competing target rows. -/
theorem neighbor_cover {q : G → ℝ} (hq : ∀ g, 0 ≤ q g)
    (E : G → Prop) (neighbor : D → Bool → J)
    (hinj : ∀ s, Function.Injective (fun i => neighbor i s))
    (active : J → G → Prop)
    (force : ∀ g, E g → ∀ i, ∃ s, active (neighbor i s) g)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (bound : ∀ S : Finset J, prob q (fun g => E g ∧ ∀ j ∈ S, active j g)
      ≤ b ^ (2 * S.card)) :
    prob q E ≤ (2 * b) ^ Fintype.card D := by
  let chosen := fun f : D → Bool => univ.image (fun i => neighbor i (f i))
  let F := fun (f : D → Bool) (g : G) => E g ∧ ∀ j ∈ chosen f, active j g
  have hcover (g : G) (hg : E g) : ∃ f, F f g := by
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice (force g hg)
    refine ⟨f, hg, ?_⟩
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact hf i
  calc
    _ ≤ ∑ f, prob q (F f) := cover_bound hq E F hcover
    _ ≤ ∑ _f : D → Bool, b ^ Fintype.card D := by
      refine sum_le_sum fun f _ => (bound (chosen f)).trans ?_
      exact pow_le_pow_of_le_one hb hb1 (selected_count neighbor hinj f)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_pow]
      norm_cast

variable [Fintype I]

/-- The fixed pair of rows may have a different family of active events
for every pair. No uniform goodness event over all pairs is required. -/
theorem collision_of_neighbors {q : G → ℝ} (hq : ∀ g, 0 ≤ q g)
    (z : G → X → Z) (x y : X) (u w : I → A)
    (neighbor : I → Bool → J)
    (hinj : ∀ s, Function.Injective (fun i => neighbor i s))
    (active : J → G → Prop)
    (force : ∀ g, z g y = z g x → ∀ i, u i ≠ w i → ∃ s, active (neighbor i s) g)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (bound : ∀ S : Finset J, prob q (fun g => z g y = z g x ∧ ∀ j ∈ S, active j g)
      ≤ b ^ (2 * S.card)) :
    collision q z x y ≤ (2 * b) ^ hamming u w := by
  let D := univ.filter fun i => u i ≠ w i
  have hh := neighbor_cover hq (fun g => z g y = z g x)
    (fun i : ↥D => neighbor i.1)
    (fun s _ _ h => Subtype.ext (hinj s h)) active
    (fun g hg i => force g hg i.1 (mem_filter.mp i.2).2) hb hb1 bound
  rw [Fintype.card_coe] at hh
  exact hh

end DistinctPressure.CollisionSum
