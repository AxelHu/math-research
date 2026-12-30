module

public import PriceSpectrum.Missing

/-! Refine marks to a requested length while recording their parent
slots. This realizes the common profile exactly at the cutoff. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a d n p : ℕ} [NeZero a]

/-- The refinement version of at_length records the whole partial
order, not only its weight congruence. -/
theorem refine_to_size (hp : 1 < p) (M : Marks a) (i : Fin a)
    (hl : size M ≤ n) (hm : size M ≡ n [MOD p-1]) (hu : n ≤ value p M i) :
    ∃ N, size N = n ∧ Above p N M ∧ value p N i = value p M i := by
  rcases hl.eq_or_lt with h | h
  · exact ⟨M,h,.refl _ _,rfl⟩
  obtain ⟨j,hij,hj⟩ := outside M i (h.trans_le hu)
  obtain ⟨T,rfl⟩ := peel hj
  have hs : size (T + mark (j-1) p) = size (T + mark j 1) + (p-1) := by
    simp only [size_add,size_mark]
    omega
  have hv : value p (T + mark (j-1) p) i = value p (T + mark j 1) i := by
    rw [value_add,split_mark hp,mark,ite_eq_right hij,add_zero,← value_add]
  obtain ⟨N,hn,he,hv'⟩ := refine_to_size hp (T + mark (j-1) p) i
    (hs.le.trans (step_gap hm h)) (by rw [hs]; simpa [Nat.ModEq] using hm) (hu.trans hv.ge)
  exact ⟨N,hn,he.trans ((Above.refl p T).add (above_split hp j)),hv'.trans hv⟩
termination_by n - size M
decreasing_by subst_vars; simp only [size_add,size_mark] at *; omega

/-- Number the marks of a sum and keep the original summand index. -/
theorem enumerate_parts (T : Fin d → Marks a) (h : size (∑ j, T j) = n) :
    ∃ (w : Fin n → Fin a) (u : Fin n → Fin d),
      (∑ t, mark (w t) 1) = ∑ j, T j ∧
      ∀ j, (∑ t, if u t = j then p ^ (w t).val else 0) = value p (T j) 0 := by
  choose v hv using fun j => enumerate_marks (M := T j) rfl
  have hc : Fintype.card (Σ j, Fin (size (T j))) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma,Fintype.card_fin]
    simp only [Fintype.card_fin]
    rwa [size_sum] at h
  let e := Fintype.equivOfCardEq hc
  let w := fun t => v (e.symm t).1 (e.symm t).2
  let u := fun t => (e.symm t).1
  have hw (j) (t : Fin (size (T j))) : w (e ⟨j,t⟩) = v j t :=
    congrArg (fun s : Σ j, Fin (size (T j)) => v s.1 s.2) (e.symm_apply_apply ⟨j,t⟩)
  refine ⟨w,u,?_,?_⟩
  · rw [← Equiv.sum_comp e (fun t => mark (w t) 1),Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => by simp only [hw]; exact (hv j).symm
  · intro j
    rw [← Equiv.sum_comp e (fun t => if u t = j then p ^ (w t).val else 0),Fintype.sum_sigma,
      sum_eq_single j]
    · simp only [hw,u,e.symm_apply_apply,ite_true]
      rw [← value_digits]
      exact congrArg (fun M => value p M 0) (hv j).symm
    · intro k _ hne
      simp [u,hne]
    · simp

/-- Every refinement of a multiset of d roots admits a d-way assignment
with those exact root characters. -/
theorem root_assignment (hp : 1 < p) (R : Fin d → Fin a)
    {N : Marks a} (hn : size N = n) (h : Above p N (∑ j, mark (R j) 1)) :
    ∃ (w : Fin n → Fin a) (u : Fin n → Fin d), (∑ t, mark (w t) 1) = N ∧
      ∀ j, PosEq p a (∑ t, if u t = j then p ^ (w t).val else 0) (p ^ (R j).val) := by
  obtain ⟨T,rfl,hT⟩ := Above.sum_parts _ _ h hp
  obtain ⟨w,u,hw,hu⟩ := enumerate_parts (p := p) T hn
  refine ⟨w,u,hw,fun j => ?_⟩
  rw [hu]
  have hb := (hT j (mem_univ _)).bound 0
  have he := (hT j (mem_univ _)).same.symm
  rw [Same] at he
  simp only [value_mark,sub_zero,mul_one] at hb he
  have hpos : 0 < p ^ (R j).val := pow_pos hp.pos _
  exact ⟨hpos.trans_le hb,hpos,he⟩

/-- The path has a simultaneous positive character profile at order d,
while every positive profile at order d+1 misses some block. -/
theorem profile_arrays (hp : 1 < p) (hd : 0 < d) (hl : d ≤ n)
    (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    ∃ w : Fin a → Fin n → ℕ,
      (∀ b i, w b i < a) ∧
      (∀ b, PosEq p a (∑ t, p ^ w b t) (∑ t, p ^ w 0 t)) ∧
      (∀ k : Fin (d+1) → ℕ, ∃ b, ∀ u : Fin n → Fin (d+1), ¬ ∀ j,
        PosEq p a (∑ t, if u t = j then p^(w b t) else 0) (k j)) ∧
      ∃ k : Fin d → ℕ, (∀ j, 0 < k j) ∧ ∀ b, ∃ u : Fin n → Fin d, ∀ j,
        PosEq p a (∑ t, if u t = j then p^(w b t) else 0) (k j) := by
  let M := evenMarks a d
  have he : size M = d := size_even
  obtain ⟨R,hR⟩ := enumerate_marks he
  choose N hn hs hv using fun i : Fin a => refine_to_size hp M i
    (he.le.trans hl) (by rw [he]; exact hm.symm) (hu.trans (even_value hp.le i))
  choose w u hw hf using fun i => root_assignment hp R (hn i)
    (show Above p (N i) (∑ j, mark (R j) 1) by rw [← hR]; exact hs i)
  refine ⟨fun b t => (w b t).val,fun b t => (w b t).isLt,?_,?_,?_⟩
  · intro b
    have hpos (j : Fin a) : 0 < value p (N j) 0 :=
      lt_of_lt_of_le (by rw [hn]; omega) (value_ge hp.le _ _)
    rw [← value_digits,← value_digits,hw,hw]
    exact ⟨hpos b,hpos 0,(hs b).same.symm.trans (hs 0).same⟩
  · exact missing hp M he w (fun i => by rw [hw]; exact hv i)
  · exact ⟨fun j => p^(R j).val,fun _ => pow_pos hp.pos _,fun b => ⟨u b,hf b⟩⟩

end PhasePrices.Spectrum
