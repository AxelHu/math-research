import SemigroupLimits.Cover
import SemigroupLimits.MinimalZero
import Mathlib.Data.Fintype.Card

/-!
# One ratio to another row per position

No simultaneous choice of disjoint primitive blocks is needed. Each
position points to one position in a different row. Its value is seen
both by its owner and by the owner of the target. A zero entry uses
the zero ratio, so padding does not create a free coordinate.
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {I A B : Type*} {R : Finset ℚ} {owner : Fin n → I}

abbrev Arrow (owner : Fin n → I) (R : Finset ℚ) :=
  {t : Fin n → Fin n × (↥R) // ∀ k, owner k ≠ owner (t k).1}

theorem arrow_count [DecidableEq I] (owner : Fin n → I) (R : Finset ℚ) :
    Fintype.card (Arrow owner R) ≤ (n * R.card)^n := by
  apply (Fintype.card_subtype_le _).trans
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

theorem find_arrow {S : Set ℤ} (hR : Ratios n S R)
    (halt : ∀ k, ∃ j, owner k ≠ owner j) (x : Fin n → ℤ) (hx : ∀ j, x j ∈ S)
    (hs : ∑ j, x j = 0)
    (hred : ∀ i s, (∀ j ∈ s, owner j = i) → (∑ j ∈ s, x j) = 0 →
      ∀ j ∈ s, x j = 0) (k : Fin n) :
    ∃ u : Fin n × (↥R), owner k ≠ owner u.1 ∧ (x k : ℚ) = (u.2 : ℚ) * x u.1 := by
  by_cases hz : x k = 0
  · obtain ⟨j, hj⟩ := halt k
    exact ⟨(j, ⟨0, hR.1⟩), hj, by simp [hz]⟩
  obtain ⟨s, hk, hm⟩ := minimal_through x hs k
  have he : ∃ j ∈ s, owner k ≠ owner j := by
    by_contra! h
    exact hz (hred (owner k) s (fun j hj => (h j hj).symm) hm.2.1 k hk)
  obtain ⟨j, hj, h'⟩ := he
  obtain ⟨r, hr, heq⟩ := hR.2 x hx s hm k hk j hj (hm.no_zero hk hz hj)
  exact ⟨(j, ⟨r, hr⟩), h', heq⟩

def Separates (owner : Fin n → I) (entry : B → Fin n → ℤ) : Prop :=
  ∀ i b c, (∀ k, owner k = i → entry b k = entry c k) → b = c

namespace Arrow

variable (t : Arrow owner R) (entry : B → Fin n → ℤ) (g : A → ℚ)

def incident (i : I) (k : Fin n) : Prop :=
  owner k = i ∨ owner (t.val k).1 = i

def Fits (i : I) (x : Fin n → A) (b : B) : Prop :=
  (∀ k, owner k = i → g (x k) = entry b k) ∧
  (∀ k, owner (t.val k).1 = i → g (x k) = ((t.val k).2 : ℚ) * entry b (t.val k).1)

def read (i : I) (x : Fin n → A) : Option B :=
  if h : ∃ b, t.Fits entry g i x b then some h.choose else none

theorem read_some {i : I} {x : Fin n → A} {b : B}
    (h : t.read entry g i x = some b) : t.Fits entry g i x b := by
  unfold read at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction

theorem read_of_fits (he : Separates owner entry) {i : I} {x : Fin n → A} {b : B}
    (h : t.Fits entry g i x b) : t.read entry g i x = some b := by
  have hex : ∃ c, t.Fits entry g i x c := ⟨b, h⟩
  rw [read, dif_pos hex]
  apply congrArg some
  apply he i
  intro k hk
  exact Int.cast_injective (α := ℚ) ((hex.choose_spec.1 k hk).symm.trans (h.1 k hk))

theorem fits_congr {i : I} {x y : Fin n → A}
    (h : ∀ k, t.incident i k → x k = y k) {b : B} (hx : t.Fits entry g i x b) :
    t.Fits entry g i y b := by
  constructor
  · intro k hk
    rw [← h k (.inl hk)]
    exact hx.1 k hk
  · intro k hk
    rw [← h k (.inr hk)]
    exact hx.2 k hk

def pattern (he : Separates owner entry) (hg : Function.Injective g) :
    Pattern n I A B where
  hit := t.incident
  read := t.read entry g
  twice k := ⟨owner k, owner (t.val k).1, t.property k, .inl rfl, .inr rfl⟩
  local_read i x y h := by
    cases h₁ : t.read entry g i x with
    | some b =>
      exact (t.read_of_fits entry g he (t.fits_congr entry g h (t.read_some entry g h₁))).symm
    | none =>
      cases h₂ : t.read entry g i y with
      | none => rfl
      | some b =>
        have hh := t.read_of_fits entry g he (t.fits_congr entry g
          (fun k hk => (h k hk).symm) (t.read_some entry g h₂))
        rw [hh] at h₁
        contradiction
  recover i x y b h₁ h₂ k hk := by
    have hx := t.read_some entry g h₁
    have hy := t.read_some entry g h₂
    apply hg
    rcases hk with hk | hk
    · exact (hx.1 k hk).trans (hy.1 k hk).symm
    · exact (hx.2 k hk).trans (hy.2 k hk).symm

end Arrow

end
end SemigroupLimits
