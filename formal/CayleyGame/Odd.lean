import CayleyGame.Cosets

/-! # Odd-order games admit a refutation -/

namespace CayleyGame

open Row

variable {X H : Type*} [Group H]

lemma parity [DecidableEq X] (x : X) (w : List X) :
    Even ((w.count x : ℤ) - alternating (fun y => if y = x then 1 else 0) w) := by
  induction w with
  | nil => simp [alternating]
  | cons y w ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + alternating (fun z => if z = x then 1 else 0) w, ?_⟩
    simp only [alternating, List.count_cons, beq_iff_eq]
    split <;> omega

variable [Fintype H]

lemma refutation_of_multiple [DecidableEq H] {v : List (Row H)} {k : ℕ}
    (hv : Cancels question v) (hr : Multiple k v) (hk : Odd k) : Refutation v := by
  have h := hr (fun x => if x = O 1 then 1 else 0)
  simp at h
  have hp := parity (O 1) v
  rw [h] at hp
  obtain ⟨a, ha⟩ := hp
  rw [Nat.odd_iff] at hk
  exact ⟨hv, Nat.odd_iff.mpr (by omega)⟩

omit [Fintype H] in
private lemma cyclic_top : IsCyclic (H ⧸ (⊤ : Subgroup H)) := by
  refine ⟨1, ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have h : QuotientGroup.mk' (⊤ : Subgroup H) x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top x)
  rw [h]
  exact ⟨0, zpow_zero _⟩

/-- Every finite group has an exact freely cancelling multiple by
a power of the group order. -/
theorem order_power :
    ∃ (j : ℕ) (v : List (Row H)), Cancels question v ∧ Multiple (Fintype.card H ^ j) v := by
  classical
  let N : Subgroup H := ⊤
  letI : Fintype N := Fintype.ofFinite _
  letI : IsCyclic (H ⧸ N) := cyclic_top
  have hN : Fintype.card N = Fintype.card H := Fintype.card_congr Subgroup.topEquiv.toEquiv
  obtain ⟨v, hv, hm⟩ := cyclic_lift N
  rw [hN] at hm
  exact ⟨_, v, hv, hm⟩

theorem odd_refutation [DecidableEq H] (h : Odd (Fintype.card H)) :
    ∃ v : List (Row H), Refutation v := by
  obtain ⟨_, v, hv, hm⟩ := order_power (H := H)
  exact ⟨v, refutation_of_multiple hv hm h.pow⟩

end CayleyGame
