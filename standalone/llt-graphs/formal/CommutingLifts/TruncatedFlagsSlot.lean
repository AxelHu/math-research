module
public import CommutingLifts.TruncatedFlagsMinor

/-!
# Sharp degree of a row contribution, including spectators and ties
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TruncatedFlags

open Finset
open scoped Classical

/-- After fixing unselected indices, one row contributes a minor. -/
structure Row where
  size : ℕ
  src : Fin size → ℕ
  tgt : Fin size → ℕ

namespace Row

variable (v : Row)

def value : ℤ := (stepMatrix v.src v.tgt).det

/-- Add one unit per selected letter to the differential degree. -/
def load : ℕ := (∑ i, v.src i) - (∑ i, v.tgt i) + v.size

def fits (l : ℕ) := ∀ i, v.src i < l

def price (l θ : ℕ) := θ * v.size + (l - θ)

theorem empty (h : v.size = 0) : v.load = 0 := by
  cases v with
  | mk n s t =>
    change n = 0 at h
    subst n
    simp [load]

theorem bound {l : ℕ} (fitsL : v.fits l) (nz : v.value ≠ 0) : v.load ≤ l := by
  have h := Step.budget (s := v.src) (t := v.tgt) nz l fitsL
  rw [Fintype.card_fin] at h
  unfold load
  omega

theorem estimate {l : ℕ} (fitsL : v.fits l) (nz : v.value ≠ 0) (θ : ℕ) :
    v.load ≤ v.price l θ := by
  by_cases h : v.size = 0
  · rw [v.empty h]
    exact Nat.zero_le _
  have a := Nat.mul_le_mul_left θ (show 1 ≤ v.size by omega)
  rw [Nat.mul_one] at a
  have b := v.bound fitsL nz
  unfold price
  omega

theorem tight {l θ : ℕ} (fitsL : v.fits l) (nz : v.value ≠ 0)
    (hp : 0 < θ) (hlt : θ < l) (heq : v.load = v.price l θ) :
    v.size = 1 ∧ v.load = l ∧ (∀ i, v.src i + 1 = l) ∧ (∀ i, v.tgt i = 0) := by
  have a : v.size ≠ 0 := by
    intro h
    rw [v.empty h, price, h, Nat.mul_zero] at heq
    omega
  have b : v.size ≤ 1 := by
    by_contra! h
    have c := Nat.mul_lt_mul_of_pos_left h hp
    rw [Nat.mul_one] at c
    have := v.bound fitsL nz
    unfold price at heq
    omega
  have size : v.size = 1 := by omega
  have full : v.load = l := by
    rw [heq, price, size, Nat.mul_one]
    omega
  refine ⟨size, full, ?_⟩
  cases v with
  | mk n s t =>
    change n = 1 at size
    subst n
    have src := fitsL (0 : Fin 1)
    simp only [load, Fin.sum_univ_one] at full
    change s 0 < l at src
    dsimp only
    constructor <;> intro i <;> rw [Subsingleton.elim i 0] <;> omega

theorem tight_value {l θ : ℕ} (fitsL : v.fits l) (nz : v.value ≠ 0)
    (hp : 0 < θ) (hlt : θ < l) (heq : v.load = v.price l θ) : v.value = 1 := by
  obtain ⟨size, _, _, ht⟩ := v.tight fitsL nz hp hlt heq
  cases v with
  | mk n s t =>
    change n = 1 at size
    subst n
    have h := ht (0 : Fin 1)
    change t 0 = 0 at h
    simp [value, stepMatrix, h]


def top (l θ : ℕ) : ℤ := if v.load = v.price l θ then v.value else 0

theorem top_eq {l θ : ℕ} (fitsL : v.fits l) (hp : 0 < θ) (hlt : θ < l) :
    v.top l θ = if v.size = 1 ∧ ∀ i, v.src i + 1 = l ∧ v.tgt i = 0 then 1 else 0 := by
  by_cases test : v.size = 1 ∧ ∀ i, v.src i + 1 = l ∧ v.tgt i = 0
  · rw [ite_eq_left test]
    obtain ⟨size, hv⟩ := test
    cases v with
    | mk n s t =>
      change n = 1 at size
      subst n
      have hi : s 0 + 1 = l ∧ t 0 = 0 := hv (0 : Fin 1)
      simp only [top, load, Fin.sum_univ_one, hi.2, Nat.sub_zero, hi.1, price, Nat.mul_one]
      rw [ite_eq_left (by omega)]
      simp [value, stepMatrix, hi.2]
  rw [ite_eq_right test, top]
  split
  · rename_i h
    by_contra nz
    obtain ⟨hs, _, hs', ht⟩ := v.tight fitsL nz hp hlt h
    exact test ⟨hs, fun i => ⟨hs' i, ht i⟩⟩
  · rfl

/-- Raise the highest occupied source level if that source was selected. -/
def bump (l : ℕ) : Row :=
  ⟨v.size, fun i => if v.src i + 1 = l then l else v.src i, v.tgt⟩

theorem fits_bump {l : ℕ} (h : v.fits l) : (v.bump l).fits (l+1) := by
  intro i
  have hi := h i
  dsimp [bump]
  split <;> omega

theorem bump_top {l θ : ℕ} (fitsL : v.fits l) (hp : 0 < θ) (hlt : θ < l) :
    (v.bump l).top (l+1) θ = v.top l θ := by
  rw [top_eq _ (v.fits_bump fitsL) hp (by omega), top_eq _ fitsL hp hlt]
  have equiv (i : Fin v.size) : (v.bump l).src i + 1 = l+1 ↔ v.src i + 1 = l := by
    have := fitsL i
    dsimp [bump]
    split <;> omega
  have same : ((v.bump l).size = 1 ∧
      ∀ i, (v.bump l).src i + 1 = l+1 ∧ (v.bump l).tgt i = 0) ↔
      (v.size = 1 ∧ ∀ i, v.src i + 1 = l ∧ v.tgt i = 0) :=
    and_congr Iff.rfl (forall_congr' fun i => and_congr (equiv i) Iff.rfl)
  exact if_congr same rfl rfl

end Row

end TruncatedFlags

end
end CommutingLifts
