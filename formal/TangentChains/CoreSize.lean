import TangentChains.Capped

/-! Finite coverage of positive optimal cores is equivalent to a uniform
bound on their sizes. No existence or isolation of optimizers is needed. -/

noncomputable section
namespace TangentChains

open ChainOptima
open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {D : Set (α → ℝ)}
    {S : Finset ι} {W : ι → α → ℝ} {n : ℕ} {w : α → ℝ} {T F : Finset α}

def Optimal (P : Set (Finset α)) (w : α → ℝ) (T : Finset α) : Prop :=
  T ∈ P ∧ ∀ U ∈ P, (∑ x ∈ U, w x) ≤ ∑ x ∈ T, w x

def Covers (P : Set (Finset α)) (D : Set (α → ℝ)) (F : Finset α) : Prop :=
  ∀ w ∈ D, ∀ T, Optimal P w T → positiveCore w T ⊆ F

def SizeBound (P : Set (Finset α)) (D : Set (α → ℝ)) (n : ℕ) : Prop :=
  ∀ w ∈ D, ∀ T, Optimal P w T → (positiveCore w T).card ≤ n

theorem Optimal.core (ht : Optimal P w T) (hp : Hereditary P) (hw : ∀ x, 0 ≤ w x) :
    Optimal P w (positiveCore w T) := by
  refine ⟨hp ht.1 (Finset.filter_subset _ _),?_⟩
  intro U hu
  rw [positiveCore_sum hw]
  exact ht.2 U hu

theorem cap_support (hp : Hereditary P) {L : ℝ} (hl : 1 < L)
    (hf : Reduces (cap P n) F S W L) {a : ι → ℝ} (ha : spanValue S W a = w)
    (hw : ∀ x, 0 ≤ w x) (ht : Optimal P w T) (hc : (positiveCore w T).card ≤ n) :
    positiveCore w T ⊆ F := by
  have hu : positiveCore w T ∈ cap P n := ⟨(ht.core hp hw).1,hc⟩
  obtain ⟨U,hU,_,he⟩ := hf a (by rw [ha]; exact hw) _ hu
  rw [ha,boost_sum,positiveCore_sum hw] at he
  intro x hx
  by_contra h
  have hs : 0 < ∑ y ∈ positiveCore w T \ F, w y :=
    Finset.sum_pos' (fun y _ => hw y) ⟨x,Finset.mem_sdiff.mpr ⟨hx,h⟩,(Finset.mem_filter.mp hx).2⟩
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hl) hs)).not_ge (he.trans (ht.2 _ hU.1))

theorem cover_small_cores (hp : Hereditary P) (hr : Represented D S W)
    (hv : ∀ i, Vanishes (W i)) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) (n : ℕ) :
    ∃ F : Finset α, ∀ w ∈ D, ∀ T, Optimal P w T →
      (positiveCore w T).card ≤ n → positiveCore w T ⊆ F := by
  by_cases hne : P.Nonempty
  · obtain ⟨F,hf⟩ := cap_reduces hp hne S hv n one_lt_two.le
    refine ⟨F,?_⟩
    intro w hw T ht hc
    obtain ⟨a,ha⟩ := hr w hw
    exact cap_support hp one_lt_two hf ha (hn w hw) ht hc
  exact ⟨∅,fun _ _ T ht => (hne ⟨T,ht.1⟩).elim⟩

theorem cover_iff_size_of_representation (hp : Hereditary P) (hr : Represented D S W)
    (hv : ∀ i, Vanishes (W i)) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) :
    (∃ F, Covers P D F) ↔ ∃ n, SizeBound P D n := by
  constructor
  · rintro ⟨F,hf⟩
    exact ⟨F.card,fun w hw T ht => Finset.card_le_card (hf w hw T ht)⟩
  rintro ⟨n,hs⟩
  obtain ⟨F,hf⟩ := cover_small_cores hp hr hv hn n
  exact ⟨F,fun w hw T ht => hf w hw T ht (hs w hw T ht)⟩

theorem cover_iff_size [Module.Finite ℝ (Submodule.span ℝ D)] (hp : Hereditary P)
    (hv : ∀ w ∈ D, Vanishes w) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) :
    (∃ F, Covers P D F) ↔ ∃ n, SizeBound P D n := by
  obtain ⟨_,_,hr,hw⟩ := finite_generators D (B := Vanishes)
    (Controlled.zero (P := P)).small hv
  exact cover_iff_size_of_representation hp hr hw hn

end TangentChains
