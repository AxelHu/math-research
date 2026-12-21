import PinnedProfiles.Reach

/-! A blind budget for free choices, independent of how exceptional times are selected. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I : Type*} [Fintype I]

/-- All capacities count distinct child labels, not paths or designated
representatives. The predicate A can include any global restriction. -/
structure Capacity (f : ℕ → Ω → I) (A : Ω → Prop) (good : ℕ → Ω → Prop)
    (J : ℕ) (H : ℕ → ℝ) (D : ℝ) : Prop where
  h_one : ∀ j < J, 1 ≤ H j
  d_one : 1 ≤ D
  root : ∀ x y, A x → A y → f 0 x = f 0 y
  regular : ∀ j < J, ∀ a, ((reached (f (j+1))
    (fun x => A x ∧ f j x = a ∧ good j x)).card : ℝ) ≤ H j
  free : ∀ j < J, ∀ a, ((reached (f (j+1))
    (fun x => A x ∧ f j x = a)).card : ℝ) ≤ D

def few (A : Ω → Prop) (good : ℕ → Ω → Prop) (J : ℕ) (E : ℝ) (x : Ω) : Prop :=
  A x ∧ count (range J) (fun j => ¬good j x) ≤ E

def scheduled (A : Ω → Prop) (good : ℕ → Ω → Prop) (J : ℕ) (s : Finset ℕ)
    (x : Ω) : Prop := A x ∧ ∀ j < J, j ∉ s → good j x

namespace Capacity

variable {f : ℕ → Ω → I} {A : Ω → Prop} {good : ℕ → Ω → Prop}
  {J : ℕ} {H : ℕ → ℝ} {D : ℝ} (C : Capacity f A good J H D)

include C

theorem fixed_product (s : Finset ℕ) :
    ((reached (f J) (scheduled A good J s)).card : ℝ) ≤
      ∏ j ∈ range J, if j ∈ s then D else H j := by
  have hh := C.h_one
  have hd := C.d_one
  apply capacity_product f _ (fun j => if j ∈ s then D else H j)
  · exact fun x y hx hy => C.root x y hx.1 hy.1
  · intro j hj
    specialize hh j hj
    split <;> linarith
  · intro j hj a
    by_cases h : j ∈ s
    · rw [if_pos h]
      refine le_trans ?_ (C.free j hj a)
      exact_mod_cast card_le_card (reached_mono (f (j+1))
        (A := fun x => scheduled A good J s x ∧ f j x = a)
        (B := fun x => A x ∧ f j x = a) (fun _ hx => ⟨hx.1.1,hx.2⟩))
    · rw [if_neg h]
      refine le_trans ?_ (C.regular j hj a)
      exact_mod_cast card_le_card (reached_mono (f (j+1))
        (A := fun x => scheduled A good J s x ∧ f j x = a)
        (B := fun x => A x ∧ f j x = a ∧ good j x)
        (fun _ hx => ⟨hx.1.1,hx.2,hx.1.2 j hj h⟩))

theorem fixed_schedule {s : Finset ℕ} (hs : s ⊆ range J) {E : ℝ} (he : (s.card : ℝ) ≤ E) :
    ((reached (f J) (scheduled A good J s)).card : ℝ) ≤ (∏ j ∈ range J, H j) * D ^ E := by
  have hh : ∀ j ∈ range J, 0 < H j := fun j hj => zero_lt_one.trans_le (C.h_one j (mem_range.mp hj))
  have hd : 0 < D := zero_lt_one.trans_le C.d_one
  refine (C.fixed_product s).trans ?_
  calc
    _ ≤ ∏ j ∈ range J, H j * (if j ∈ s then D else 1) := by
      apply prod_le_prod
      · intro j hj
        have hp := hh j hj
        split <;> positivity
      · intro j hj
        split
        · exact le_mul_of_one_le_left hd.le (C.h_one j (mem_range.mp hj))
        · rw [mul_one]
    _ = (∏ j ∈ range J, H j) * D ^ s.card := by
      rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr hs, prod_const]
    _ ≤ _ := by
      rw [← Real.rpow_natCast D]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le C.d_one he)
        (prod_pos hh).le

theorem compress (E : ℝ) :
    ((reached (f J) (few A good J E)).card : ℝ) ≤ 2 ^ J * ((∏ j ∈ range J, H j) * D ^ E) := by
  let S := (range J).powerset.filter fun s => (s.card : ℝ) ≤ E
  let T := fun s => reached (f J) (scheduled A good J s)
  have hsub : reached (f J) (few A good J E) ⊆ S.biUnion T := by
    intro a ha
    obtain ⟨x,⟨hx,hE⟩,ha⟩ := mem_reached.mp ha
    let s := (range J).filter fun j => ¬good j x
    rw [count_card] at hE
    have hs : s ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
      unfold s
      convert hE using 4
    refine mem_biUnion.mpr ⟨s,hs,mem_reached.mpr ⟨x,⟨hx,?_⟩,ha⟩⟩
    exact fun j hj h => by_contra fun hn => h (mem_filter.mpr ⟨mem_range.mpr hj,hn⟩)
  have ht (s) (hs : s ∈ S) : ((T s).card : ℝ) ≤ (∏ j ∈ range J, H j) * D ^ E := by
    obtain ⟨hh,he⟩ := mem_filter.mp hs
    exact C.fixed_schedule (mem_powerset.mp hh) he
  have hS : (S.card : ℝ) ≤ 2 ^ J := by
    have h := card_le_card (show S ⊆ (range J).powerset from filter_subset _ _)
    rw [card_powerset,card_range] at h
    exact_mod_cast h
  have hh : 0 < ∏ j ∈ range J, H j := prod_pos fun j hj =>
    zero_lt_one.trans_le (C.h_one j (mem_range.mp hj))
  have hd := C.d_one
  exact (union_card hsub ht).trans (mul_le_mul_of_nonneg_right hS (by positivity))

end Capacity

end PinnedProfiles
