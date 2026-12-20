import RareLevels.Level
import RareLevels.Holder

/-!
Two rare indicators, indexed by true and false. The positive first
heights are indexed by I. The extra slot none collects first height
zero. The resulting two direction classes are indexed by their winner.
-/

noncomputable section
namespace RareLevels.Two
open Finset

variable {I : Type*} {p q A α γ τ : ℝ} {s t f g m : I → ℝ} {d₀ : Bool → Bool → ℝ}

def direction (p q α γ τ : ℝ) (c j : Bool) :=
  if j then mean p q α τ c else mean p q γ (1-τ) (!c)

def ratio (s t : I → ℝ) (j : Bool) : Option I → ℝ
  | none => 0
  | some i => if j then s i else t i

def size (s t f g m : I → ℝ) (d₀ : Bool → Bool → ℝ) (c j : Bool) : Option I → ℝ
  | none => d₀ c j
  | some i => if j then (f i + if c then m i else 0)/s i
    else (g i + if c then 0 else m i)/t i

def compatible (p α γ τ : ℝ) (s t : I → ℝ) :=
  ∀ i, τ = rate p α (s i) / (rate p α (s i) + rate p γ (t i))

def firstFree (p q α γ τ : ℝ) (d₀ : Bool → Bool → ℝ) :=
  ∑ c, ∑ j, d₀ c j * direction p q α γ τ c j

def slot (q A : ℝ) (s t f g m : I → ℝ) (d₀ : Bool → Bool → ℝ)
    (i : Option I) (c j : Bool) :=
  keep q A (ratio s t j i) (size s t f g m d₀ c j i)

theorem direction_nonneg (hpq : p.HolderConjugate q)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) (c j : Bool) :
    0 ≤ direction p q α γ τ c j := by
  unfold direction
  split
  · exact mean_nonneg hpq hα hτ.1 hτ.2 _
  · exact mean_nonneg hpq hγ (sub_nonneg.mpr hτ.2) (sub_le_self _ hτ.1) _

theorem ratio_nonneg (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (j : Bool) (i : Option I) : 0 ≤ ratio s t j i := by
  cases i with
  | none => exact le_rfl
  | some i => cases j; exact (ht i).le; exact (hs i).le

theorem size_nonneg (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hd : ∀ c j, 0 ≤ d₀ c j) (c j : Bool) (i : Option I) :
    0 ≤ size s t f g m d₀ c j i := by
  cases i with
  | none => exact hd _ _
  | some i =>
    have h₁ := hs i
    have h₂ := ht i
    have h₃ := hf i
    have h₄ := hg i
    have h₅ := hm i
    cases c <;> cases j <;> simp [size] <;> positivity

theorem slot_none (hpq : p.HolderConjugate q) (A : ℝ) (hd : ∀ c j, 0 ≤ d₀ c j)
    (s t f g m : I → ℝ) (c j : Bool) :
    slot q A s t f g m d₀ none c j = d₀ c j := by
  rw [slot,keep,ratio,size,deduction,zero_mul,mul_zero,
    Real.zero_rpow (one_div_pos.mpr hpq.symm.pos).ne',sub_zero,max_eq_left (hd c j)]

theorem slot_charge (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hα : 0 < α) (hγ : 0 < γ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hτ : compatible p α γ τ s t) (d₀ : Bool → Bool → ℝ) (i : I) :
    levelGain p q α γ (s i) (t i) (f i) (g i) (m i) ≤
      unit p q A * ((1-1/q)*(α+γ)) +
        ∑ c, ∑ j, slot q A s t f g m d₀ (some i) c j * direction p q α γ τ c j := by
  have h := level_charge hpq ha (hs i) (ht i) hα hγ (hf i) (hg i) (hm i)
  have hz := add_pos (rate_pos p hα (hs i)) (rate_pos p hγ (ht i))
  have he : 1-τ = rate p γ (t i) / (rate p α (s i) + rate p γ (t i)) := by
    rw [hτ i,sub_eq_iff_eq_add,← add_div,add_comm (rate p γ (t i)),div_self hz.ne']
  apply h.trans
  simp only [Fintype.sum_bool,slot,ratio,size,direction,linear,
    Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false,add_zero,← he,← hτ i]
  exact le_of_eq (by ring)

end RareLevels.Two
