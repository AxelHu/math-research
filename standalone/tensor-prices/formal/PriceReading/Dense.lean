module

public import PriceReading.Full

/-! Pairwise meeting chords need only one overlap among three supports. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Reading

open Polynomial
variable {I W : Type*} [Fintype I] {pos : I → Set Plane} {live : W → I → Prop}
  {d : ℕ}
open scoped Classical


theorem three_count (A B C : Finset I)
    (h : Fintype.card I < A.card + B.card + C.card) :
    (∃ i ∈ A, i ∈ B) ∨ (∃ i ∈ A, i ∈ C) ∨ ∃ i ∈ B, i ∈ C := by
  by_contra! hn
  have hab : Disjoint A B := Finset.disjoint_left.mpr (fun _ => hn.1 _)
  have hac : Disjoint A C := Finset.disjoint_left.mpr (fun _ => hn.2.1 _)
  have hbc : Disjoint B C := Finset.disjoint_left.mpr (fun _ => hn.2.2 _)
  have hle := Finset.card_le_univ ((A ∪ B) ∪ C)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩),
    Finset.card_union_of_disjoint hab] at hle
  exact (not_le.mpr h) hle

def activeSet (live : W → I → Prop) (w : W) := Finset.univ.filter (live w)

theorem overlap_triple (s : Finset W)
    (hp : ∀ w ∈ s, Fintype.card I < 3 * (activeSet live w).card)
    (meet : ∀ i j, ∃ x, x ∈ convexHull ℝ (pos i) ∧ x ∈ convexHull ℝ (pos j)) :
    ∃ x, ∀ w ∈ s, x ∈ hull pos live w := by
  have hl : ∀ w, ∀ i ∈ activeSet live w, live w i :=
    fun _ _ hi => (Finset.mem_filter.mp hi).2
  have witness : ∀ u v w, w ∈ s → (∃ i ∈ activeSet live u, i ∈ activeSet live v) →
      ∃ x, x ∈ hull pos live u ∧ x ∈ hull pos live v ∧ x ∈ hull pos live w := by
    intro u v w hw h
    obtain ⟨i,hi,hj⟩ := h
    have hc := hp w hw
    obtain ⟨j,hk⟩ := Finset.card_pos.mp (show 0 < (activeSet live w).card by omega)
    obtain ⟨x,hx,hy⟩ := meet i j
    exact ⟨x,copy_subset (hl u i hi) hx,copy_subset (hl v i hj) hx,copy_subset (hl w j hk) hy⟩
  apply helly_triples s (fun _ _ => convex_convexHull _ _)
  intro u hu v hv w hw
  have h1 := hp u hu
  have h2 := hp v hv
  have h3 := hp w hw
  rcases three_count (activeSet live u) (activeSet live v) (activeSet live w)
      (by omega) with h | h | h
  · exact witness u v w hw h
  · obtain ⟨x,hx,hy,hz⟩ := witness u w v hv h
    exact ⟨x,hx,hz,hy⟩
  · obtain ⟨x,hx,hy,hz⟩ := witness v w u hu h
    exact ⟨x,hz,hx,hy⟩

open Polynomial
variable {F : Type*} [Field F] {a : I → F}

theorem active_count {P : W → F[X]} {w : W} (ha : Function.Injective a)
    (h : P w ≠ 0 ∧ (P w).natDegree ≤ d) :
    Fintype.card I ≤ (activeSet (active a P) w).card + d := by
  let R := Finset.univ.filter fun i => ¬ active a P w i
  have he : (activeSet (active a P) w).card + R.card = Fintype.card I := by
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (active a P w)).trans
      Finset.card_univ
  have hle : R.card ≤ (P w).roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn a _ ha.injOn
    intro i hi
    exact Multiset.mem_toFinset.mpr ((mem_roots h.1).mpr
      (not_not.mp (Finset.mem_filter.mp hi).2))
  rw [← he]
  apply Nat.add_le_add_left
  exact hle.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans h.2))

theorem dense_chords_recover {G : Type*} [Finite F] [AddGroup G] [Fintype G]
    {P : G →+ F[X]} (ha : Function.Injective a)
    (h : ∀ w, w ≠ 0 → P w ≠ 0 ∧ (P w).natDegree ≤ d)
    (hd : 3*d < 2 * Fintype.card I)
    (meet : ∀ i j, ∃ x, x ∈ convexHull ℝ (pos i) ∧ x ∈ convexHull ℝ (pos j)) :
    FullReading pos a P := by
  let s := Finset.univ.filter fun w : G => w ≠ 0
  have hm : ∀ w, w ∈ s ↔ w ≠ 0 := by simp [s]
  have hp : ∀ w ∈ s, Fintype.card I < 3 * (activeSet (active a P) w).card := by
    intro w hw
    have := active_count (P := P) ha (h w ((hm w).mp hw))
    omega
  obtain ⟨z,hz⟩ := overlap_triple s hp meet
  exact full_of_center (z := z) (fun w hw => hz w ((hm w).mpr hw))


end Reading
end PhasePrices
