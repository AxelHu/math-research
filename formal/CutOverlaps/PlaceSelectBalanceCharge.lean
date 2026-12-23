import CutOverlaps.PlaceSelectBalancePool

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

/-- Label every member by one allowed tag. The tags need not be
unique and some may be unused. -/
theorem charge {X Y : Type*} [Fintype Y] [Nonempty Y] (U : Finset X) (weight : X → ℝ)
    (tag : X → Y → Prop) (cover : ∀ i ∈ U, ∃ b, tag i b) :
    ∃ b, ∃ V ⊆ U, (∀ i ∈ V, tag i b) ∧
      (∑ i ∈ U, weight i) ≤ (Fintype.card Y:ℝ) * (∑ i ∈ V, weight i) := by
  choose! g r using cover
  let B := fun b => U.filter (fun i => g i = b)
  obtain ⟨b,_,top⟩ := Finset.univ.exists_max_image (fun b => ∑ i ∈ B b, weight i)
    Finset.univ_nonempty
  refine ⟨b,B b,Finset.filter_subset _ _,?_,?_⟩
  · intro i hi
    obtain ⟨h,rfl⟩ := Finset.mem_filter.mp hi
    exact r i h
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (g i)) weight]
  exact (Finset.sum_le_sum top).trans_eq (by simp)

theorem Pool.upper [Fintype A] (h : Pool F W w) (hs : 0 ≤ s) :
    height q s W w ≤ Real.log (Fintype.card A) * w.length := by
  have sub : W ⊆ (Finset.univ : Finset (Fin w.length → A)).image List.ofFn := by
    intro i hi
    have e := (h.same _ hi).length_eq
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    generalize w.length = n at *
    subst n
    exact ⟨i.get,List.ofFn_get _⟩
  have b : (W.card:ℝ) ≤ (Fintype.card A:ℝ)^w.length := by
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at le
    exact_mod_cast le
  have d := Real.log_le_log h.pos b
  rw [Real.log_pow,mul_comm] at d
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_pos q w).le (norm_le _ _)) hs)).trans d

def label (n : ℕ) (w : List A) (counts : A → Fin (n+1)) : Prop :=
  ∀ a, w.count a = (counts a).val

theorem fit (h : w.length ≤ n) : ∃ b, label n w b :=
  ⟨fun a => ⟨w.count a,Nat.lt_succ_of_le (List.count_le_length.trans h)⟩,fun _ => rfl⟩

theorem perm {b : A → Fin (n+1)} (e : label n u b) (f : label n v b) : u.Perm v :=
  List.perm_iff_count.mpr fun a => (e a).trans (f a).symm

end Balance

end CutOverlaps.History.Sets.Guard
