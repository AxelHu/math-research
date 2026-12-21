import SpreadProjections

/-! Actual labels attained by arbitrary paths, without a measurability or finiteness requirement on paths. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I K : Type*} [Fintype I] [Fintype K]

/-- A label counts once if some admissible path visits it. -/
def reached (f : Ω → I) (A : Ω → Prop) : Finset I :=
  univ.filter fun i => ∃ x, A x ∧ f x = i

theorem mem_reached {f : Ω → I} {A : Ω → Prop} {i : I} :
    i ∈ reached f A ↔ ∃ x, A x ∧ f x = i := by
  simp [reached]

theorem reached_mono (f : Ω → I) {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    reached f A ⊆ reached f B := by
  intro i hi
  obtain ⟨x,ha,hx⟩ := mem_reached.mp hi
  exact mem_reached.mpr ⟨x,h x ha,hx⟩

theorem reached_single {f : Ω → I} {A : Ω → Prop}
    (h : ∀ x y, A x → A y → f x = f y) : (reached f A).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_reached.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_reached.mp hj
  exact h x y hx hy

omit [Fintype I] [Fintype K] in
theorem union_card {s : Finset I} {t : I → Finset K} {u : Finset K} {C : ℝ}
    (h : u ⊆ s.biUnion t) (hc : ∀ i ∈ s, ((t i).card : ℝ) ≤ C) :
    (u.card : ℝ) ≤ s.card * C := by
  have hn := (card_le_card h).trans card_biUnion_le
  calc
    _ ≤ ∑ i ∈ s, ((t i).card : ℝ) := by exact_mod_cast hn
    _ ≤ ∑ _i ∈ s, C := sum_le_sum hc
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem reached_next (f : Ω → I) (g : Ω → K) (A : Ω → Prop) {C : ℝ}
    (h : ∀ i, ((reached g (fun x => A x ∧ f x = i)).card : ℝ) ≤ C) :
    ((reached g A).card : ℝ) ≤ (reached f A).card * C := by
  refine union_card (t := fun i => reached g (fun x => A x ∧ f x = i)) ?_ (fun i _ => h i)
  intro j hj
  obtain ⟨x,hx,hj⟩ := mem_reached.mp hj
  exact mem_biUnion.mpr ⟨f x,mem_reached.mpr ⟨x,hx,rfl⟩,mem_reached.mpr ⟨x,⟨hx,rfl⟩,hj⟩⟩

/-- Products of local capacities apply to the final set of paths itself.
Any tests may inspect the full path, both past and future. -/
theorem capacity_product (f : ℕ → Ω → I) (A : Ω → Prop) (C : ℕ → ℝ)
    {J : ℕ} (hroot : ∀ x y, A x → A y → f 0 x = f 0 y)
    (hn : ∀ j < J, 0 ≤ C j)
    (hc : ∀ j < J, ∀ i, ((reached (f (j+1)) (fun x => A x ∧ f j x = i)).card : ℝ) ≤ C j) :
    ((reached (f J) A).card : ℝ) ≤ ∏ j ∈ range J, C j := by
  induction J with
  | zero =>
    rw [prod_range_zero]
    exact_mod_cast reached_single hroot
  | succ J ih =>
    rw [prod_range_succ]
    apply (reached_next (f J) (f (J+1)) A (hc J (Nat.lt_succ_self _))).trans
    exact mul_le_mul_of_nonneg_right (ih
      (fun j hj => hn j (Nat.lt_succ_of_lt hj)) (fun j hj => hc j (Nat.lt_succ_of_lt hj)))
      (hn J (Nat.lt_succ_self _))

end PinnedProfiles
