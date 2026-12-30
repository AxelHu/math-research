module

public import PriceMerge.Transport

/-!
# Counting each merged coefficient once per possible vacancy

For two or more vacancies, two distinct choices each bound the original
coefficient by the sum of errors in one slice. With one vacancy the
odd-cycle identity pays for twice that coefficient on its own.
Reindexing all slices at any one site counts exactly the mass of the
corresponding merge. The resulting bound is quadratic in the number of
sites even when all even orders are present.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

variable {m : ℕ} [NeZero m] {y : Sites m → ℝ}

/-- Each vacancy selects a slice by adding that site to the support. -/
def charge (y : Sites m → ℝ) (S : Sites m) (i : Fin m) : ℝ :=
  if i ∉ S then errorSum y (insert i S) else 0

theorem charge_nonneg (y : Sites m → ℝ) (S : Sites m) (i : Fin m) : 0 ≤ charge y S i := by
  unfold charge
  split
  · exact errorSum_nonneg _ _
  exact le_rfl

theorem le_charge (hm : 1 < m) (y : Sites m → ℝ) {S : Sites m} {a b : Fin m}
    (ha : a ∉ S) (hb : b ∉ S) (hne : b ≠ a) : |y S| ≤ charge y S a := by
  have hd : insert a S ≠ univ := by
    intro he
    have hh : b ∈ insert a S := he.symm ▸ mem_univ b
    exact (mem_insert.mp hh).elim hne hb
  rw [charge,ite_eq_left ha]
  simpa only [slice,ite_eq_left (mem_insert_self _ _),erase_insert ha] using
    slice_proper hm y hd a

theorem twice_le_charges (hm : 1 < m) {S : Sites m} (hs : S ≠ univ)
    (he : y S ≠ 0 → Even S.card) : 2 * |y S| ≤ ∑ i, charge y S i := by
  by_cases hz : y S = 0
  · rw [hz,abs_zero,mul_zero]
    exact sum_nonneg fun i _ => charge_nonneg y S i
  obtain ⟨a,ha⟩ := not_forall.mp (mt eq_univ_of_forall hs)
  by_cases hv : ∃ b, b ∉ S ∧ b ≠ a
  · obtain ⟨b,hb,hne⟩ := hv
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := {a,b}) (charge_nonneg y S))
    rw [sum_pair hne.symm,two_mul]
    exact add_le_add (le_charge hm y ha hb hne) (le_charge hm y hb ha hne.symm)
  have hu : insert a S = univ := by
    refine eq_univ_of_forall fun i => mem_insert.mpr ?_
    by_cases hi : i ∈ S
    · exact Or.inr hi
    exact Or.inl (by_contra fun hn => hv ⟨i,hi,hn⟩)
  have ho := (he hz).add_one
  rw [← card_insert_of_notMem ha,hu,card_univ,Fintype.card_fin] at ho
  refine le_trans ?_ (single_le_sum (f := charge y S) (fun _ _ => charge_nonneg _ _ _) (mem_univ a))
  rw [charge,ite_eq_left ha]
  have hbound := around_odd (slice y (insert a S)) (errorAt y (insert a S))
    ho (fun i => (slice_edge hm y (show i ∈ insert a S by rw [hu]; exact mem_univ _)).le) a
  simpa only [slice,ite_eq_left (mem_insert_self _ _),erase_insert ha,errorSum] using hbound

theorem sum_charge_le (y : Sites m → ℝ) (i : Fin m) :
    ∑ S ∈ proper m, charge y S i ≤ ∑ D, errorSum y D := by
  apply le_trans (sum_le_univ_sum_of_nonneg (fun S => charge_nonneg y S i))
  have he : ∑ S, charge y S i = ∑ D : Sites m with i ∈ D, errorSum y D := by
    unfold charge
    rw [← sum_filter]
    refine sum_bij' (fun S _ => insert i S) (fun D _ => D.erase i)
      (fun _ _ => mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩)
      (fun _ _ => mem_filter.mpr ⟨mem_univ _,notMem_erase _ _⟩)
      (fun _ hs => erase_insert (mem_filter.mp hs).2)
      (fun _ hd => insert_erase (mem_filter.mp hd).2) (fun _ _ => rfl)
  rw [he]
  exact sum_le_univ_sum_of_nonneg (errorSum_nonneg y)

theorem proper_le_slices (hm : 1 < m) (he : ∀ S, y S ≠ 0 → Even S.card) :
    2 * ∑ S ∈ proper m, |y S| ≤ m * ∑ D, errorSum y D := by
  rw [mul_sum]
  calc
    _ ≤ ∑ S ∈ proper m, ∑ i, charge y S i :=
      sum_le_sum fun S hs => twice_le_charges hm (mem_erase.mp hs).1 (he S)
    _ = ∑ i, ∑ S ∈ proper m, charge y S i := sum_comm
    _ ≤ ∑ _i : Fin m, ∑ D, errorSum y D := sum_le_sum fun i _ => sum_charge_le y i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [NeZero m] in
theorem error_eq_mass (d : ℕ → ℝ) (z : Vec (m+1)) (a : Fin (m+1)) :
    ∑ D, errorAt (weighted d z) D a = mass d (merge a z) := by
  unfold errorAt mass
  rw [← sum_filter]
  symm
  refine sum_bij (fun T _ => insert a (T.map a.succAboveEmb))
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩) ?_ ?_ ?_
  · intro T _ U _ he
    have hh := congrArg (fun D : Sites (m+1) => D.erase a) he
    simp only [erase_insert (lift_avoids _ _),map_inj] at hh
    exact hh
  · intro D hd
    obtain ⟨T,hT⟩ := lift_exists (notMem_erase a D)
    exact ⟨T,mem_univ _,by rw [hT,insert_erase (mem_filter.mp hd).2]⟩
  intro T _
  rw [erase_insert (lift_avoids _ _),weighted_merge]

omit [NeZero m] in
theorem proper_le_all_merges (d : ℕ → ℝ) {z : Vec (m+1)} (hm : 1 < m+1)
    (he : ∀ S, z S ≠ 0 → Even S.card) :
    2 * ∑ S ∈ proper (m+1), |weighted d z S| ≤
      ((m+1 : ℕ) : ℝ) * ∑ a, mass d (merge a z) := by
  have hp := proper_le_slices (y := weighted d z) hm
    (fun S hn => he S (fun hs => hn (by simp [weighted,hs])))
  unfold errorSum at hp
  rw [sum_comm (f := fun D i => errorAt (weighted d z) D i)] at hp
  simpa only [error_eq_mass] using hp

omit [NeZero m] in
/-- Uniform estimates on the merged masses cost only m²/2 in ambient
size m, independently of how many different orders are active. -/
theorem proper_of_merges {d : ℕ → ℝ} {z : Vec (m+1)} (hm : 1 < m+1)
    (he : ∀ S, z S ≠ 0 → Even S.card) {B : ℝ}
    (hb : ∀ a, mass d (merge a z) ≤ B) :
    ∑ S ∈ proper (m+1), |weighted d z S| ≤ ((m+1 : ℕ) : ℝ)^2 / 2 * B := by
  have hs : ∑ a, mass d (merge a z) ≤ ((m+1 : ℕ) : ℝ) * B := by
    have h := sum_le_sum (s := univ) (fun a _ => hb a)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h
  have hp := (proper_le_all_merges d hm he).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  linarith only [hp]

end PhasePrices.Merge
