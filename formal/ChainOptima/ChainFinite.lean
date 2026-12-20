import ChainOptima.UniformReduction
import Mathlib.Order.Preorder.Chain

/-! No infinite chain in the relevant set is the condition needed for
the recursion. A uniform height bound is sufficient but not required. -/

noncomputable section
namespace ChainOptima

open SharpChain
open scoped Classical

variable {α : Type*} [PartialOrder α] {A B : Set α} {n : ℕ}

def ChainFiniteOn (A : Set α) : Prop :=
  ∀ C ⊆ A, IsChain (· ≤ ·) C → C.Finite

def chainsIn (A : Set α) : Set (Finset α) :=
  {T | LinearSet T ∧ (T : Set α) ⊆ A}

theorem ChainFiniteOn.mono (h : ChainFiniteOn A) (hs : B ⊆ A) : ChainFiniteOn B :=
  fun C hc => h C (hc.trans hs)

theorem ChainFiniteOn.iUnion {ι : Type*} [Finite ι] {D : ι → Set α}
    (h : ∀ i, ChainFiniteOn (D i)) : ChainFiniteOn (⋃ i, D i) := by
  intro C hc ht
  have hf (i : ι) := h i (C ∩ D i) Set.inter_subset_right (ht.mono Set.inter_subset_left)
  refine (Set.finite_iUnion hf).subset ?_
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc hx)
  exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩

theorem ChainFiniteOn.of_height (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ChainFiniteOn A := by
  intro C _ hc
  by_contra h
  obtain ⟨T,hT,ht⟩ := Set.Infinite.exists_subset_card_eq h (n+1)
  have := hn T (fun _ _ hx hy => hc.total (hT hx) (hT hy))
  omega

theorem ChainFiniteOn.system (h : ChainFiniteOn A) : System (chainsIn A) := by
  refine ⟨⟨fun _ _ hx _ => (Finset.notMem_empty _ hx).elim,
    fun _ hx => (Finset.notMem_empty _ hx).elim⟩,?_,?_⟩
  · intro T U ht hu
    exact ⟨fun _ _ hx hy => ht.1 (hu hx) (hu hy),fun _ hx => ht.2 (hu hx)⟩
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  have hs : StrictMono f := strictMono_nat_of_lt_succ fun n => (hf n).2
  let C := ⋃ n, (f n : Set α)
  have hc : C ⊆ A := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact (hf i).1.2 (hs.monotone (Nat.le_succ i) hi)
  have ht : IsChain (· ≤ ·) C := by
    intro x hx y hy _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    exact (hf (max i j)).1.1
      (hs.monotone (show i ≤ max i j + 1 by omega) hi)
      (hs.monotone (show j ≤ max i j + 1 by omega) hj)
  let H := h C hc ht
  have hb (i) : f i ⊆ H.toFinset := fun _ hx => H.mem_toFinset.mpr
    (Set.mem_iUnion.mpr ⟨i,hx⟩)
  have hg (i : ℕ) : i ≤ (f i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (Finset.card_lt_card (hf i).2))
  exact Nat.not_succ_le_self _ ((hg _).trans (Finset.card_le_card (hb (H.toFinset.card+1))))

end ChainOptima
