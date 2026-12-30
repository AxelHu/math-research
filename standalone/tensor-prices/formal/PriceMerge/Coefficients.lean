module

public import PriceMerge.Parity

/-!
# Merging two neighboring positions in an integer coefficient vector

The new ground set has the original cyclic order with the position a
deleted. The merged site is represented by the old successor of a.
A term supported on both sites vanishes. If a term uses just one of
the sites, its coefficient is added to the coefficient of the other
placement. All active orders are preserved.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

abbrev Vec (m : ℕ) := Sites m → ℤ

variable {m : ℕ} {A : ℕ → Prop} {d : ℕ → ℝ}

/-- Allowed orders can be any collection, not necessarily an interval. -/
def Supported (A : ℕ → Prop) (z : Vec m) : Prop :=
  ∀ S, z S ≠ 0 → A S.card

def weighted (d : ℕ → ℝ) (z : Vec m) (S : Sites m) : ℝ :=
  d S.card * (z S : ℝ)

def mass (d : ℕ → ℝ) (z : Vec m) : ℝ :=
  ∑ S, |weighted d z S|

theorem mass_eq (hd : ∀ n, 0 ≤ d n) (z : Vec m) :
    mass d z = ∑ S, d S.card * |(z S : ℝ)| := by
  simp only [mass,weighted,abs_mul,abs_of_nonneg (hd _)]

theorem weight_le_mass (d : ℕ → ℝ) (z : Vec m) (S : Sites m) :
    |weighted d z S| ≤ mass d z :=
  single_le_sum (f := fun T => |weighted d z T|) (fun _ _ => abs_nonneg _) (mem_univ S)

theorem Supported.weighted {z : Vec m} (h : Supported A z) (d : ℕ → ℝ)
    (S : Sites m) (hn : Merge.weighted d z S ≠ 0) : A S.card :=
  h S fun he => hn (by simp [Merge.weighted,he])

theorem Supported.add {z w : Vec m} (hz : Supported A z) (hw : Supported A w) :
    Supported A (z+w) := by
  intro S hn
  by_cases hs : z S = 0
  · exact hw S (by simpa only [Pi.add_apply,hs,zero_add] using hn)
  exact hz S hs

theorem Supported.neg {z : Vec m} (hz : Supported A z) : Supported A (-z) := by
  intro S hn
  exact hz S (fun hs => hn (by simp [hs]))

theorem supported_zero (A : ℕ → Prop) : Supported A (0 : Vec m) := by
  intro S hn
  exact (hn rfl).elim

theorem lift_avoids (a : Fin (m+1)) (T : Sites m) : a ∉ T.map a.succAboveEmb := by
  intro ha
  obtain ⟨i,_,hi⟩ := mem_map.mp ha
  exact a.succAbove_ne i hi

theorem lift_exists {S : Sites (m+1)} {a : Fin (m+1)} (ha : a ∉ S) :
    ∃ T : Sites m, T.map a.succAboveEmb = S := by
  refine ⟨univ.filter fun i => a.succAbove i ∈ S,?_⟩
  ext b
  simp only [mem_map,mem_filter,mem_univ,true_and,Fin.succAboveEmb_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  intro hb
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (show b ≠ a from fun he => ha (he ▸ hb))
  exact ⟨i,hi.symm ▸ hb,hi⟩

/-- The full merge, with no externally supplied coefficient estimates. -/
def merge (a : Fin (m+1)) (z : Vec (m+1)) : Vec m :=
  fun T => read z a (T.map a.succAboveEmb)

theorem Supported.merge {z : Vec (m+1)} (h : Supported A z) (a : Fin (m+1)) :
    Supported A (Merge.merge a z) := by
  intro T hn
  let S := T.map a.succAboveEmb
  have he : S.card = T.card := card_map a.succAboveEmb
  rw [← he]
  by_cases hS : z S = 0
  · change read z a S ≠ 0 at hn
    by_cases hb : a+1 ∈ S
    · rw [← card_move (lift_avoids a T) hb]
      exact h (move a S) (by simpa only [read,ite_eq_left hb,hS,zero_add] using hn)
    exact (hn (by rw [read,ite_eq_right hb,hS])).elim
  exact h S hS

theorem weighted_merge (d : ℕ → ℝ) (a : Fin (m+1)) (z : Vec (m+1)) (T : Sites m) :
    weighted d (merge a z) T = read (weighted d z) a (T.map a.succAboveEmb) := by
  by_cases hb : a+1 ∈ T.map a.succAboveEmb
  · simp only [weighted,merge,read,ite_eq_left hb,card_move (lift_avoids a T) hb,
      card_map,Int.cast_add,mul_add]
  simp only [weighted,merge,read,ite_eq_right hb,card_map]

end PhasePrices.Merge
