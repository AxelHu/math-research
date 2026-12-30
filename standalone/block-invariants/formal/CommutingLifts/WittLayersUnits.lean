module
public import CommutingLifts.WittLayersRecover

/-!
# Recovery of all truncations, including the pure powers, from the unit group and odd readings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Sample

def units (p s : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun q => (q - 1) / p ^ s + 1).prod

def height (a : List ℕ) (s : ℕ) : ℕ :=
  (a.map fun e => e - s).sum

def truncs (p : ℕ) (l a : List ℕ) := l ++ a.map (fun e => p ^ e)

variable {p s : ℕ} {l m a b : List ℕ}

theorem units_zero (p : ℕ) (hl : ∀ q ∈ l, 0 < q) : units p 0 l = l.prod := by
  unfold units
  congr 1
  calc
    _ = l.map id := List.map_congr_left fun q h => by simp [Nat.sub_add_cancel (hl q h)]
    _ = l := List.map_id _

theorem units_pos (p s : ℕ) (l : List ℕ) : 0 < units p s l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons q l ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem ceil_power (hp : 1 < p) (e s : ℕ) :
    (p ^ e - 1) / p ^ s + 1 = p ^ (e - s) := by
  have hp0 : 0 < p := by omega
  have hh := Nat.pow_pos (n := s) hp0
  by_cases h : e ≤ s
  · have hle := Nat.pow_le_pow_right hp0 h
    rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.div_eq_of_lt]
    all_goals omega
  have hh' := Nat.pow_pos (n := e - s) hp0
  have heq : p ^ (e - s) * p ^ s = p ^ e := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hm : (p ^ (e - s) - 1 + 1) * p ^ s = p ^ e := by
    rw [Nat.sub_add_cancel hh', heq]
  have h' := hm
  rw [add_mul, one_mul] at h'
  rw [Nat.div_eq_of_lt_le (k := p ^ (e - s) - 1) (by omega) (by omega)]
  omega

theorem profile (hp : 1 < p) (l a : List ℕ) (s : ℕ) :
    units p s (truncs p l a) = units p s l * p ^ height a s := by
  simp only [truncs, units, List.map_append, List.prod_append]
  congr 1
  induction a with
  | nil => simp [height]
  | cons e a ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ceil_power hp, ih]
    simp [height, pow_add]

theorem difference (a : List ℕ) (s : ℕ) :
    height a s + height a (s+2) = 2 * height a (s+1) + a.count (s+1) := by
  induction a with
  | nil => simp [height]
  | cons x xs ih =>
    simp only [height, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at *
    split <;> omega

theorem heights_determine (ha : ∀ e ∈ a, 0 < e) (hb : ∀ e ∈ b, 0 < e)
    (eq : ∀ s, height a s = height b s) : a.Perm b := by
  apply List.perm_iff_count.mpr
  rintro (_ | s)
  · rw [List.count_eq_zero.mpr (show 0 ∉ a from fun h => (ha 0 h).false),
        List.count_eq_zero.mpr (show 0 ∉ b from fun h => (hb 0 h).false)]
  have ht := difference a s
  rw [eq, eq, eq, difference b] at ht
  exact (Nat.add_left_cancel ht).symm

/-- l lists the exponents with nontrivial prime-to-p part, a lists
the logarithms of the pure powers. The condition on l is equivalent to
q not dividing P, since P is a power of p at least the product. -/
theorem reconstruction (hp : 1 < p) (P Q : ℕ) (hu : 0 < Q) (hP : Q ≤ P)
    (hl : ∀ q ∈ l, eligible Q P q) (hm : ∀ q ∈ m, eligible Q P q)
    (ha : ∀ e ∈ a, 0 < e) (hb : ∀ e ∈ b, 0 < e)
    (units_match : ∀ s, units p s (truncs p l a) = units p s (truncs p m b))
    (odd_match : ∀ q, eligible Q P q → reading P l q = reading P m q) :
    (truncs p l a).Perm (truncs p m b) := by
  have hlm := recover hu hP hl hm odd_match
  have hab : a.Perm b := by
    apply heights_determine ha hb
    intro s
    have hs := units_match s
    have h1 : units p s l = units p s m :=
      (hlm.map (fun q => (q - 1) / p ^ s + 1)).prod_eq
    rw [profile hp, profile hp, h1] at hs
    exact (Nat.pow_right_inj hp).mp (Nat.mul_left_cancel (units_pos _ _ _) hs)
  exact hlm.append (hab.map _)

end Sample

end WittLayers

end
end CommutingLifts
