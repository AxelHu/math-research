module

public import PriceWitt.Encode

/-! Every minimum array on an edge is a single endpoint assignment. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

variable {r : Bool → I → ℕ} {k : J → ℕ} {e : DigitArray K (Bool × I) J}

def rowCost (p a : ℕ) (e : DigitArray K (Bool × I) J) (b : Bool) (i : I) : ℕ :=
  ∑ j, digitWeight p a (e ((b,i),j)).val

def blockCost (p a : ℕ) (e : DigitArray K (Bool × I) J) (b : Bool) : ℕ :=
  ∑ i, rowCost p a e b i

omit hp [Field K] [CharP K p] in
theorem length_cost (e : DigitArray K (Bool × I) J) (b : Bool) :
    e.length p a = blockCost p a e b + blockCost p a e (!b) := by
  rw [DigitArray.length, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  exact rfl

omit [Field K] [CharP K p] [Fintype I] in
private theorem row_empty (ha : Fintype.card K = p^a) {b : Bool} {i : I}
    (h : rowCost p a e b i = 0) (j : J) : (e ((b,i),j)).val = 0 := by
  exact (digit_zero_iff (by rw [← ha]; exact (e _).isLt)).mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h j (mem_univ _))

omit [Field K] [CharP K p] [Fintype I] in
private theorem row_spike (ha : Fintype.card K = p^a) {b : Bool} {i : I}
    (h : rowCost p a e b i = 1) :
    ∃ j : J, ∀ t, (e ((b,i),t)).val = if j = t then e.row (b,i) else 0 := by
  unfold rowCost at h
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero :
    ∑ j, digitWeight p a (e ((b,i),j)).val ≠ 0)
  have hz : ∑ t ∈ univ.erase j, digitWeight p a (e ((b,i),t)).val = 0 := by
    rw [← sum_erase_add _ _ hj] at h
    omega
  have hg (t : J) (ht : t ≠ j) : (e ((b,i),t)).val = 0 := by
    exact (digit_zero_iff (by rw [← ha]; exact (e _).isLt)).mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz t
        (mem_erase.mpr ⟨ht,mem_univ _⟩))
  refine ⟨j, fun t => ?_⟩
  by_cases ht : t = j
  · subst t
    rw [ite_eq_left rfl, DigitArray.row, sum_eq_single j (fun u _ hu => hg u hu) (by simp)]
  rw [ite_eq_right (Ne.symm ht), hg t ht]

omit [Field K] [CharP K p] hp in
private theorem full_cost (b : Bool) (h : ∀ i, rowCost p a e b i ≠ 0) :
    Fintype.card I ≤ blockCost p a e b := by
  have hh : ∑ _ : I, 1 ≤ blockCost p a e b :=
    sum_le_sum fun i _ => Nat.pos_of_ne_zero (h i)
  simpa using hh

omit [Field K] [CharP K p] in
private theorem light_side [Nonempty I] (ha : Fintype.card K = p^a)
    (h : e.length p a ≤ Fintype.card I) :
    ∃ (b : Bool) (i : I), e.row (!b,i) = 0 := by
  suffices ∃ (b : Bool) (i : I), rowCost p a e b i = 0 by
    obtain ⟨b, i,hi⟩ := this
    refine ⟨!b, i, ?_⟩
    rw [Bool.not_not, DigitArray.row]
    exact sum_eq_zero fun j _ => row_empty ha hi j
  by_contra! hg
  have h₁ := full_cost true (hg true)
  have h₂ := full_cost (!true) (hg (!true))
  rw [length_cost _ true] at h
  have hh : 0 < Fintype.card I := Fintype.card_pos
  omega

omit [Field K] [CharP K p] hp in
private theorem cost_rigidity {b : Bool} (h : e.length p a ≤ Fintype.card I)
    (hg : ∀ i, rowCost p a e b i ≠ 0) :
    (∀ i, rowCost p a e b i = 1) ∧ (∀ i, rowCost p a e (!b) i = 0) := by
  rw [length_cost _ b] at h
  have h₁ := full_cost b hg
  have h₂ : blockCost p a e (!b) = 0 := by omega
  have h₃ : ∑ _ : I, 1 = blockCost p a e b := by simp; omega
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact ((sum_eq_sum_iff_of_le (fun i _ => Nat.pos_of_ne_zero (hg i))).mp h₃ i (mem_univ _)).symm
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h₂ i (mem_univ _)

/-- Equality cases on an edge. It suffices to test coefficients that differ
from one in a single pair of matching coordinates. -/
theorem classify [Nonempty I] (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (hr : ∀ b i, r b i < a) (hq : ∀ b i, p ^ r b i < Fintype.card K)
    (he : e.Admissible (coordinate K p r) (common K p r) k)
    (h : e.length p a ≤ Fintype.card I) :
    ∃ (b : Bool) (u : I → J), e = encode hq b u ∧ Fits K p (r b) k u := by
  obtain ⟨b, j, hj⟩ := light_side ha h
  have eq (i : I) (hi : e.row (b,i) < Fintype.card K) :
      e.row (b,i) = p ^ r b i :=
    small_character hi (pow_pos hp.out.pos _) (by rw [ha]; exact atom_bound ha2 (hr b i))
      (forced_row he b j hj i)
  have hn (i : I) : rowCost p a e b i ≠ 0 := by
    intro hz
    have hrow : e.row (b,i) = 0 := sum_eq_zero fun t _ => row_empty ha hz t
    have hg := eq i (by rw [hrow]; exact Fintype.card_pos)
    exact (pow_pos hp.out.pos _).ne' (hg.symm.trans hrow)
  obtain ⟨hb, hnb⟩ := cost_rigidity h hn
  choose u hu using fun i => row_spike ha (hb i)
  have heq : e = encode hq b u := by
    funext ⟨⟨b',i⟩,t⟩
    apply Fin.ext
    by_cases ht : b' = b
    · subst b'
      have hi := (e ((b,i),u i)).isLt
      rw [hu, ite_eq_left rfl] at hi
      simp [encode, hu, eq i hi, apply_ite Fin.val]
    have ht' : b' = !b := by cases b <;> cases b' <;> simp_all
    rw [ht', row_empty ha (hnb i) t]
    simp [encode]
  exact ⟨b, u, heq, (encode_admissible hq b u).mp (heq ▸ he)⟩

theorem length_lower [Nonempty I] (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (hr : ∀ b i, r b i < a)
    (he : e.Admissible (coordinate K p r) (common K p r) k) :
    Fintype.card I ≤ e.length p a := by
  by_contra! h
  have hq (b : Bool) (i : I) : p ^ r b i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hr b i)
  obtain ⟨b,u,hb,_⟩ := classify ha ha2 hr hq he h.le
  rw [hb, encode_length hq b u hr] at h
  exact lt_irrefl _ h

end PhasePrices.Witt.Path
