module

public import PriceFiber.Tag

/-! Normal weights of whole letters and simultaneous arguments. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {b l : ℕ}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)
variable {ι : Type*} (L : ι → V →ₗ[K] K)
local notation "A" => rays p a K V
local notation "D" => Products.columns (rays p a K V) m
local notation "E" => Products.columns (Products.columns (rays p a K V) m) b


theorem root (ha : Fintype.card K = p^a) (M : Marks a) :
    ∃ B : Marks a, ∀ N, Witt.ExponentsEq K (value p M 0) (value p N 0) →
      Above p N B := by
  have hpos := hp.out.one_lt
  rcases (Nat.zero_le (size M)).eq_or_lt with he | hm
  · rw [eq_zero_of_size he.symm,value_zero]
    refine ⟨0,fun N hn => ?_⟩
    have hz : value p N 0 = 0 := by
      rcases (Witt.ExponentsEq.iff_card ha).mp hn with h | h
      · exact h.2
      · exact (lt_irrefl _ h.1).elim
    have hze := value_ge hpos.le N 0
    rw [hz] at hze
    rw [eq_zero_of_size (Nat.eq_zero_of_le_zero hze)]
    exact .refl ..
  obtain ⟨B,hb,hs,hd⟩ := normal hpos M hm
  refine ⟨B,fun N hn => ?_⟩
  obtain he | ⟨_,hf,he⟩ := (Witt.ExponentsEq.iff_card ha).mp hn
  · exact ((lt_of_lt_of_le hm (value_ge hpos.le M 0)).ne' he.1).elim
  have hN : 0 < size N := by
    by_contra! he
    rw [eq_zero_of_size (Nat.eq_zero_of_le_zero he),value_zero] at hf
    omega
  exact ⟨hs.trans he,normal_le hpos hN (hs.trans he) hd,fun he => (hb.ne' he).elim⟩

theorem letter_root (ha : Fintype.card K = p^a) (X : Paint (Fin m) a) :
    ∃ B : Paint (Fin m) a, ∀ Y : Paint (Fin m) a, tag p K Y = tag p K X → Covers p Y B := by
  choose B h using fun c => root ha (X c)
  refine ⟨B,fun Y ht c => h c _ ?_⟩
  exact fun u => congrFun (congrFun ht.symm c) u

theorem array_root (ha : Fintype.card K = p^a) (X : Fin b → Paint (Fin m) a) :
    ∃ B : Fin b → Paint (Fin m) a, ∀ Y : Fin b → Paint (Fin m) a, tags p K Y = tags p K X →
      ∀ j, Covers p (Y j) (B j) := by
  choose B h using fun j => letter_root ha (X j)
  exact ⟨B,fun Y ht j => h j _ (funext fun c => congrFun ht (j,c))⟩

omit hp in
theorem merge_covers {X Y : Fin b → Paint (Fin m) a}
    (h : ∀ j, Covers p (X j) (Y j)) :
    Covers p (∑ j, X j) (∑ j, Y j) := by
  induction (univ : Finset (Fin b)) using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact covers_self p _
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact covers_add (h j) ih

end PhasePrices.Fiber
