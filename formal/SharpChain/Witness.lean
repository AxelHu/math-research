import SharpChain.IncidenceMass

/-! A finite weighted lattice whose every chain leaves at least the
claimed score outside. Equality follows on an optimal allocation. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical

structure Witness (W : ℕ → ℕ) (d n : ℕ) (s : ℝ) where
  carrier : Type
  [finite : Finite carrier]
  [lat : Lattice carrier]
  [bot : OrderBot carrier]
  [top : OrderTop carrier]
  r : carrier → ℕ
  w : carrier → ℝ
  S : Finset carrier
  strict : StrictMono r
  low : r ⊥ = 0
  high : r ⊤ = d
  inside : ∀ x ∈ S, 1 ≤ r x ∧ r x < d
  nonneg : ∀ x, 0 ≤ w x
  pos : ∀ x ∈ S, 0 < w x
  size : S.card = n
  width : ∀ j, 1 ≤ j → j < d → (level S r j).card ≤ W j
  cross : crossMass S S w = s
  outside : ∀ T, LinearSet T → s ≤ ∑ x ∈ S \ T, w x

attribute [instance] Witness.finite Witness.lat Witness.bot Witness.top

theorem chain_size {α : Type} [PartialOrder α] {r : α → ℕ} {S T : Finset α}
    (hr : StrictMono r) {d : ℕ} (hi : ∀ x ∈ S, 1 ≤ r x ∧ r x < d) (hc : LinearSet T) :
    (S ∩ T).card ≤ d-1 := by
  let f := fun x => r x-1
  have hs : (S ∩ T).image f ⊆ Finset.range (d-1) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have h := hi _ (Finset.mem_inter.mp hx).1
    rw [Finset.mem_range]
    unfold f
    omega
  have hi' : Set.InjOn f (S ∩ T : Finset α) := by
    intro x hx y hy he
    have hx' := hi _ (Finset.mem_inter.mp hx).1
    have hy' := hi _ (Finset.mem_inter.mp hy).1
    unfold f at he
    by_contra hne
    rcases hc (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 with h|h
    · have := hr (lt_of_le_of_ne h hne)
      omega
    have := hr (lt_of_le_of_ne h (Ne.symm hne))
    omega
  have h := Finset.card_le_card hs
  rwa [Finset.card_image_iff.mpr hi',Finset.card_range] at h

namespace Incidence

variable {X Y : Type} [Fintype X] [Fintype Y] {R : X → Y → Prop}
    {W : ℕ → ℕ} {d n : ℕ} {s a : ℝ}

def witness (h : FourFree R) (hd : 2 ≤ d) (hy : ∀ _ : Y, 2 < d)
    (ha : 0 < a) (hc : Fintype.card X + Fintype.card Y = n)
    (hw : ∀ j, 1 ≤ j → j < d → max (Fintype.card X) (Fintype.card Y) ≤ W j)
    (hp : ((Fintype.card X:ℝ) * (Fintype.card X - 1) +
       (Fintype.card Y:ℝ) * (Fintype.card Y - 1) + 2 * missingCount R) * a^2 = s)
    (hs : s ≤ ((n:ℝ)-↑(d-1))*a) : Witness W d n s := by
  letI := lattice h
  have hi (x) (hx : x ∈ interior R) : 1 ≤ rank d x ∧ rank d x < d := by
    rcases Finset.mem_union.mp hx with hpt|hln
    · obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hpt
      exact ⟨le_rfl,hd⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hln
    exact ⟨(by decide : 1 ≤ 2),hy l⟩
  have hn := (interior_card R).trans hc
  refine { carrier := Incidence R
           r := rank d
           w := fun _ => a
           S := interior R
           strict := rank_strict hd hy
           low := rfl
           high := rfl
           inside := hi
           nonneg := fun _ => ha.le
           pos := fun _ _ => ha
           size := hn
           width := fun j hj hj' => (rank_width R d j).trans (hw j hj hj')
           cross := (interior_cross R a).trans hp
           outside := ?_ }
  intro T hT
  have hb := chain_size (rank_strict hd hy) hi hT
  have he := Finset.card_sdiff_add_card_inter (interior R) T
  rw [hn] at he
  rw [Finset.sum_const,nsmul_eq_mul]
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ ha.le)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show n ≤ (interior R \ T).card + (d-1) by omega)

end Incidence
end SharpChain.Profile
