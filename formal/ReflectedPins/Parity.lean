import ReflectedPins.Move

/-! Pair each shifted incoming index with its successor. The pairs are disjoint and use at most the given total variation. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n u b k : ℕ} {p q E : ℝ} (R : Rows n p q E)

def pick (b k u : ℕ) := k-shift b u

theorem pick_inj (b k : ℕ) : Set.InjOn (pick b k) (R.stations b k : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  unfold pick shift at he
  unfold shift at hi₂ hj₂
  omega

theorem paired (b k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (∑ u ∈ R.stations b k, (g (pick b k u)+g (pick b k u+1))) ≤
      ∑ j ∈ range (k+2), g j := by
  let s := R.stations b k
  let f := pick b k
  let h : ℕ → ℕ := fun i => f i+1
  have hf : Set.InjOn f s := R.pick_inj b k
  have hh : Set.InjOn h s :=
    fun _ hi _ hj he => hf hi hj (Nat.add_right_cancel he)
  have hfg : Disjoint (s.image f) (s.image h) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,he⟩ := mem_image.mp hi'
    have hu' := (mem_filter.mp hu).2.2
    have hv' := (mem_filter.mp hv).2.2
    unfold h f pick shift at he
    unfold shift at hu' hv'
    omega
  have hsub : s.image f ∪ s.image h ⊆ range (k+2) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with hl|hr
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hl
      unfold f pick
      omega
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hr
      unfold h f pick
      omega
  have hm := sum_le_sum_of_subset_of_nonneg (f:=g) hsub (fun j _ _ => hg j)
  rw [sum_union hfg,sum_image hf,sum_image hh] at hm
  rw [sum_add_distrib]
  exact hm

theorem pair_variation (hb : b ∈ R.S) (hk : k < b) :
    (∑ u ∈ R.stations b k, |R.α (pick b k u+1)-R.α (pick b k u)|) ≤ E := by
  have hn := R.support_limit hb
  exact (inject_sum (pick b k) (fun i => |R.α (i+1)-R.α i|)
    (fun _ _ => abs_nonneg _) (fun i _ => mem_range.mpr (by unfold pick;omega))
    (R.pick_inj b k)).trans R.variation

theorem packet (hu : u ∈ R.stations b k) :
    2*(p-R.c b k) ≤
      (p-R.α (pick b k u)+(p-R.α (pick b k u+1)))+2*R.moved b u k+
        |R.α (pick b k u+1)-R.α (pick b k u)| := by
  have hm : R.α (pick b k u)-R.c b k ≤ R.moved b u k := by
    rw [moved,if_pos (mem_filter.mp hu).2]
    exact le_max_left _ _
  linarith only [hm,le_abs_self (R.α (pick b k u+1)-R.α (pick b k u))]

theorem parity (hb : b ∈ R.S) (hk : k < b) :
    2*(p-R.c b k)*(R.stations b k).card ≤
      (p-q)*(k+2:ℝ)+2*E+2*R.column b k := by
  have hn := R.support_limit hb
  have hi := R.input (k+2) (by omega)
  push_cast at hi
  have hg := R.paired b k (fun i => p-R.α i) (fun i => sub_nonneg.mpr (R.ceiling i))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hg
  push_cast at hg
  have hs := sum_le_sum (s:=R.stations b k) fun u hu => R.packet hu
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum] at hs
  linarith only [hs,hg,hi,R.pair_variation hb hk,R.one_column b k]

end Rows

end ReflectedPins
