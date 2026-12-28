module
public import CommutingLifts.CumulantsWords
public import CommutingLifts.CumulantsForest

/-!
# Column specialization on repeated-letter splines and the valid pivot
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

def column (K : Type*) [CommRing K] : MvPolynomial V K →ₐ[K] MvPolynomial C K :=
  aeval fun u => X (g.col u)

@[simp] theorem column_X (u : V) : g.column K (X u) = X (g.col u) := aeval_X _ _

def factor (K : Type*) [CommRing K] (p : Pairs C) : MvPolynomial C K :=
  X p.val.1 - X p.val.2

theorem divisor {p : Pairs C} {u v : V} (h : g.Step p u v) :
    factor K p ∣ (X (g.col u) - X (g.col v)) := by
  rcases g.options h with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
  · rw [hu,hv]; exact dvd_rfl
  · rw [hu,hv,← neg_sub]
    exact dvd_neg.mpr dvd_rfl

variable [Fintype V]

def alt (f : A.Word → MvPolynomial V K) (w : A.Word) : MvPolynomial C K :=
  g.column K (Paths.alt g.group (fun τ => f (A.act w τ)) 1)

theorem pair_divides {d E : V → V → Prop} (hd : g.Cut d)
    {f : A.Word → MvPolynomial V K} (hf : A.Spl E f) (w : A.Word)
    (p : Pairs C) (he : ∀ u v, g.Step p u v → ¬d u v → E u v) :
    factor K p ^ Fintype.card (g.Mark p) ∣ g.alt A f w := by
  let P := g.packing hd p
  refine P.forest.alternating P.src P.distinct P.triple P.different
    g.group P.swap_closed (fun τ => f (A.act w τ)) ?_
    (fun u => X (g.col u)) (factor K p) ?_ 1
  · intro e τ
    rw [P.link, swap_comm, A.act_mul]
    exact hf _ _ (he _ _ (P.step e).1 (P.step e).2) _
  · intro e
    rw [P.link]
    exact g.divisor (P.step e).1

theorem expand (f : A.Word → MvPolynomial V K) (w : A.Word) :
    g.alt A f w = ∑ τ ∈ g.group,
      MvPolynomial.C (((Perm.sign τ : ℤ) : K)) * g.column K (f (A.act w τ)) := by
  simp only [alt,Paths.alt,one_mul,map_sum,map_mul,column,aeval_C,algebraMap_eq]

theorem add (f k : A.Word → MvPolynomial V K) (w : A.Word) :
    g.alt A (f+k) w = g.alt A f w + g.alt A k w := by
  simp only [g.expand, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem scale (r : MvPolynomial V K) (f : A.Word → MvPolynomial V K) (w : A.Word) :
    g.alt A (r • f) w = g.column K r * g.alt A f w := by
  rw [g.expand,g.expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm]

theorem vanish {f : A.Word → MvPolynomial V K} {u v : V} (hv : g.Vert u v)
    (hf : ∀ y, X u - X v ∣ f y - f (A.act y (swap u v))) (w : A.Word) :
    g.alt A f w = 0 := by
  let h : Perm V → MvPolynomial C K := fun τ => g.column K (f (A.act w τ))
  have he : g.alt A f w = Paths.alt g.group h 1 := by
    simp only [g.expand,Paths.alt,h,one_mul]
  rw [he]
  apply MvPolynomial.ext
  intro m
  change (Paths.alt g.group h 1).coeff m = 0
  apply Paths.alt_cancel g.group h 1 m (g.forward hv).ne' (g.closed hv.1)
  intro τ
  have hz := map_dvd (g.column K) (hf (A.act w τ))
  rw [map_sub,map_sub,column_X,column_X,hv.1,sub_self,zero_dvd_iff,sub_eq_zero] at hz
  unfold h
  rw [A.act_mul,hz]

variable [LinearOrder L]

theorem maximal {w : A.Word} (hw : g.Valid (A.read w))
    {τ : Perm V} (ht : τ ∈ g.group) (hn : τ ≠ 1) :
    A.act w τ < w := by
  let s := Finset.univ.filter (fun i => τ i ≠ i)
  have hs : s.Nonempty := by
    by_contra h
    apply hn
    ext i
    by_contra hne
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  let i := s.min' hs
  have hi : τ i ≠ i := (mem_filter.mp (s.min'_mem hs)).2
  have fixed (j : V) (hj : j < i) : τ j = j := by
    by_contra hne
    exact (not_le.mpr hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _,hne⟩))
  apply A.before i
  · intro j hj
    rw [A.read_act,fixed _ hj]
  have hlt : i < τ i := lt_of_le_of_ne (le_of_not_gt
    (fun h => hi (τ.injective (fixed _ h)))) hi.symm
  have hc := (g.member τ).mp ht i
  have hy := (g.order _ _).mp hlt
  rw [hc] at hy
  rw [A.read_act]
  exact g.climb hw hc (by rcases hy with h|h; · omega
                          exact (lt_irrefl _ h.2).elim)

theorem pivot {w : A.Word} (hw : g.Valid (A.read w))
    {f : A.Word → MvPolynomial V K} (he : ∀ y, y < w → f y = 0) :
    g.alt A f w = g.column K (f w) := by
  rw [g.expand,Finset.sum_eq_single_of_mem _ g.identity]
  · simp
  · intro τ ht hn
    rw [he _ (g.maximal A hw ht hn),map_zero,mul_zero]

end Grid

end Cumulants

end
end CommutingLifts
