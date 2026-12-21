import JointImages.Digits.Layers

/-!
# Finite dilution

Average over a finite grid without introducing an ambient measure.
Delete every word having a close partner, even if several partners collide.
-/

open Finset
noncomputable section
namespace JointImages.Digits

/-- If outside a single coordinate a sample determines the last value on
the exceptional set, the exceptional fraction is at most the reciprocal of
the alphabet size. The proof restores the discarded coordinate arbitrarily. -/
theorem one_coordinate {L : Type*} [Fintype L] [DecidableEq L] {R : ℕ}
    (E : Finset (L → Fin R)) (i : L)
    (h : ∀ u ∈ E, ∀ v ∈ E, (∀ j, j ≠ i → u j = v j) → u i = v i) :
    E.card * R ≤ Fintype.card (L → Fin R) := by
  let f : (↥E × Fin R) → L → Fin R := fun z => Function.update z.1.val i z.2
  have hi : Function.Injective f := by
    rintro ⟨⟨u, hu⟩, a⟩ ⟨⟨v, hv⟩, b⟩ he
    change Function.update u i a = Function.update v i b at he
    have hab : a = b := by simpa using congrFun he i
    have hrest (j : L) (hj : j ≠ i) : u j = v j := by
      simpa only [Function.update_of_ne hj] using congrFun he j
    have huv : u = v := funext fun j => by
      by_cases hj : j = i
      · subst j
        exact h u hu v hv hrest
      · exact hrest j hj
    subst v b
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

/-- The exceptional samples for each ordered pair need not be independent.
They can be defined using a different coordinate for each pair. -/
theorem retain_half {X Ω : Type*} [Fintype X] [Fintype Ω] [Nonempty Ω]
    (hX : 0 < Fintype.card X) (bad : X → X → Finset Ω)
    (hbad : ∀ x y, (bad x y).card * (2 * Fintype.card X) ≤ Fintype.card Ω) :
    ∃ u : Ω, ∃ T : Finset X, Fintype.card X ≤ 2 * T.card ∧
      ∀ x ∈ T, ∀ y, u ∉ bad x y := by
  classical
  let N := Fintype.card X
  let E := fun x => univ.biUnion (bad x)
  have hE (x : X) : 2 * (E x).card ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_right _ hX
    calc
      2 * (E x).card * N = (E x).card * (2 * N) := by ring
      _ ≤ (∑ y, (bad x y).card) * (2 * N) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ y, (bad x y).card * (2 * N) := sum_mul _ _ _
      _ ≤ ∑ _y : X, Fintype.card Ω := sum_le_sum fun y _ => hbad x y
      _ = Fintype.card Ω * N := by simp [N, Nat.mul_comm]
  let D := fun u => univ.filter fun x => u ∈ E x
  have hD : ∑ u, 2 * (D u).card ≤ ∑ _u : Ω, N := by
    calc
      _ = ∑ x, 2 * (E x).card := by
        simp only [D, card_filter, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, ← card_filter, filter_mem_eq_inter, univ_inter]
      _ ≤ ∑ _x : X, Fintype.card Ω := sum_le_sum fun x _ => hE x
      _ = _ := by simp [N, Nat.mul_comm]
  obtain ⟨u, _, hu⟩ := exists_le_of_sum_le univ_nonempty hD
  refine ⟨u, univ.filter fun x => u ∉ E x, ?_, ?_⟩
  · have ha := card_filter_add_card_filter_not (s := univ) (fun x => u ∈ E x)
    rw [card_univ] at ha
    change 2 * (univ.filter fun x => u ∈ E x).card ≤ Fintype.card X at hu
    omega
  · intro x hx y hy
    exact (mem_filter.mp hx).2 (mem_biUnion.mpr ⟨y, mem_univ _, hy⟩)

end JointImages.Digits
