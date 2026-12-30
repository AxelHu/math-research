module
public import CommutingLifts.MatroidTestsSeries
public import CommutingLifts.MatroidTestsSpanning
public import CommutingLifts.CumulantsMainLLT

/-!
# LLT filling formula with the selected spanning copies in every alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Grid Stock Polynomial Alternant

namespace Flats

variable {s d n : ℕ} {V C T L : Type*}
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [LinearOrder L] {g : Grid V C T} (D : g.Setting s)
    {P : Type*} [SemilatticeInf P] [OrderTop P] [Fintype P] (F : Flats s d P)

open Multigraph ColorTable

/-- The inversions with their pairwise shift already subtracted.
Different pairs of inputs may give the same pair of colors. -/
abbrev Copies (u : V → L) := (e : Pairs T) × Fin (g.attacks u e - D.b e)

def left (u : V → L) (i : Copies D u) := D.c i.1.val.1

def right (u : V → L) (i : Copies D u) := D.c i.1.val.2

def weight (u : V → L) : ℤ[X] :=
  if g.Valid u then F.spanning (left D u) (right D u) else 0

def test (n : ℕ) := enumerate (F.weight D (L := Fin n))

def raw (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  F.mobius (fun a => ∏ i : Quotient a, D.llt (D.inBlock a i) n)

theorem denominator (u : V → Fin n) :
    (X-1)^d * F.weight D u = F.mobius (fun a => D.value a u) := by
  by_cases h : g.Valid u
  · rw [weight, ite_eq_left h, expansion]
    congr 1
    funext a
    rw [Grid.Setting.value, ite_eq_left h]
    apply congrArg ((X : ℤ[X]) ^ ·)
    rw [Multigraph.internal,Fintype.sum_sigma]
    unfold Grid.Setting.total
    refine sum_congr rfl fun e _ => ?_
    change (∑ _ : Fin (g.attacks u e - D.b e),
      if a (D.c e.val.1) (D.c e.val.2) then 1 else 0) = _
    by_cases he : a (D.c e.val.1) (D.c e.val.2) <;> simp [he]
  · simp [weight,Grid.Setting.value,h,mobius]

theorem by_stock (a : Part s) (u : V → Fin n) :
    collect (D.value a) u =
      ∑ i : g.Tableau (inventory u), (X : ℤ[X]) ^ (D.w (inventory u) a i) := by
  trans ∑ x : (inventory u).Word, D.value a ((inventory u).read x)
  · unfold collect
    exact sum_congr (univ_eq _ _) fun _ _ => rfl
  unfold Grid.Setting.value
  rw [← sum_filter]
  simp only [Grid.Setting.w, Grid.exponent, g.inv_eq]
  exact sum_subtype (p := fun x => g.Valid ((inventory u).read x)) _
    (fun x => mem_filter.trans (and_iff_right (mem_univ _)))
    (fun x => (X : ℤ[X])^(D.total a ((inventory u).read x)))

theorem collect_mobius {W : Type*} [Fintype W]
    (f : Part s → (W → Fin n) → ℤ[X]) (u : W → Fin n) :
    collect (fun x => F.mobius (fun a => f a x)) u =
      F.mobius (fun a => collect (f a) u) := by
  exact (F.mobius_sum univ (fun x a => f a ((inventory u).read x))).symm

theorem inventory_denominator (u : V → Fin n) :
    (X-1)^d * collect (F.weight D) u = F.numerator (D.w (inventory u)) := by
  trans F.mobius (fun a => collect (D.value a) u)
  · rw [← F.collect_mobius (fun a => D.value a)]
    rw [collect, collect, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => F.denominator D _
  · exact congrArg F.mobius (funext fun a => by_stock D a u)

theorem inventory_coefficient (u : V → Fin n) (j : ℕ) :
    (collect (F.weight D) u).coeff j = F.coefficient (D.w (inventory u)) j :=
  F.read_coefficient _ (F.inventory_denominator D u) j

end Flats

end MatroidTests

end
end CommutingLifts
