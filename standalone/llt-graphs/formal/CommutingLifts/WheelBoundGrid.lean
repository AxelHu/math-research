module
public import CommutingLifts.WheelBoundLoad
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Unisolvence of a wheel polynomial of least degree on a single coordinate hyperplane
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WheelBound

open Finset
open scoped Classical

namespace Grid

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [CommRing K] [IsDomain K] [CharZero K]
    {r : ℕ} {f g : MvPolynomial σ K}

/-- At the classical specialization the wheel is the union of equal-coordinate flats. -/
def Wheel (r : ℕ) (f : MvPolynomial σ K) : Prop :=
  ∀ (v : σ → K) (x : K), r < #{i | v i = x} → eval v f = 0

def point (a : σ → ℕ) (i : σ) : K := ↑(a i + 1 : ℕ)

theorem hits (hf : f ≠ 0) :
    ∃ a : σ → ℕ, (∑ i, a i) ≤ f.totalDegree ∧ eval (point a) f ≠ 0 := by
  let lift : ℕ → K := fun j => ↑(j+1 : ℕ)
  have hinj : Function.Injective lift := by
    intro i j hij
    exact Nat.succ.inj (Nat.cast_injective (R := K) hij)
  obtain ⟨e, he, hd⟩ := f.support.exists_mem_eq_sup (support_nonempty.mpr hf)
    (fun t => t.sum fun _ m => m)
  have hdeg : f.totalDegree = e.degree := by
    rw [Finsupp.degree_apply]
    exact hd
  let S (i : σ) := (range (e i+1)).image lift
  have ht (i) : e i < #(S i) := by
    dsimp only [S]
    rw [card_image_of_injective _ hinj, card_range]
    exact Nat.lt_succ_self _
  obtain ⟨v, hv, hn⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f e
    (mem_support_iff.mp he) hdeg S ht
  choose a ha hva using fun i => mem_image.mp (hv i)
  refine ⟨a, ?_, ?_⟩
  · rw [hdeg, Finsupp.degree_eq_sum]
    exact sum_le_sum (fun i _ => Nat.le_of_lt_succ (mem_range.mp (ha i)))
  · rwa [show point a = v from funext hva]

theorem minimum (hf : f ≠ 0) (hr : 0 < r)
    (hz : ∀ a : σ → ℕ, eval (point a) f ≠ 0 → ∀ j, #{i | a i = j} ≤ r) :
    Load.cost r (Fintype.card σ) ≤ f.totalDegree := by
  obtain ⟨a, ha, hn⟩ := hits hf
  exact (Load.least a (hz a hn) hr).trans ha

omit [IsDomain K] [CharZero K] in
theorem Wheel.bound (h : Wheel r f) (a : σ → ℕ) (ha : eval (point a) f ≠ 0)
    (j : ℕ) : #{i | a i = j} ≤ r := by
  by_contra! hc
  apply ha
  apply h _ (↑(j+1 : ℕ))
  refine lt_of_lt_of_le hc (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by simp [point, (mem_filter.mp hi).2]⟩

theorem Wheel.degree (h : Wheel r f) (hf : f ≠ 0) (hr : 0 < r) :
    Load.cost r (Fintype.card σ) ≤ f.totalDegree :=
  minimum hf hr h.bound

theorem Wheel.determine (hr : 0 < r) (hf : Wheel r f) (hg : Wheel r g)
    (i : σ) (hd : X i ∣ f - g)
    (he : (f - g).totalDegree ≤ Load.cost r (Fintype.card σ)) : f = g := by
  have hw : Wheel r (f-g) := by
    intro v x hx
    simp [hf v x hx, hg v x hx]
  obtain ⟨u, hu⟩ := hd
  by_contra hn
  have un : u ≠ 0 := by
    intro e
    exact sub_ne_zero.mpr hn (by rw [hu,e,mul_zero])
  rw [hu, totalDegree_mul_of_isDomain (X_ne_zero i) un, totalDegree_X] at he
  have hh : Load.cost r (Fintype.card σ) ≤ u.totalDegree := by
    apply minimum un hr
    intro a ha
    apply hw.bound a
    rw [hu, map_mul, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (a i))) ha
  omega

end Grid

end WheelBound

end
end CommutingLifts
