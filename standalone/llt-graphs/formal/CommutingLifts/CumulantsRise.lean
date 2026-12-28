module
public import CommutingLifts.CumulantsCompareStep

/-!
# The unit change in separate diagram variables and in tableau degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} {D B : g.Setting s} {e : Pairs T}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

/-- A single admissible unit increase. -/
structure Rise (D B : g.Setting s) (e : Pairs T) : Prop where
  col : B.c = D.c
  amount : ∀ t, B.b t = D.b t + if t = e then 1 else 0

variable (D) (e)

def advance (ok : D.b e < g.minimum e) : g.Setting s where
  c := D.c
  b t := D.b t + if t = e then 1 else 0
  ok t := by
    by_cases ht : t = e
    · simpa [ht] using ok
    · simpa [ht] using D.ok t

omit [Fintype T] in
theorem advance_one (ok : D.b e < g.minimum e) : Rise D (D.advance e ok) e :=
  ⟨rfl,fun _ => rfl⟩

def joined (π : Part s) : Prop := π (D.c e.val.1) (D.c e.val.2)

def factorAt (π : Part s) (K : Type*) [CommRing K] : MvPolynomial T K :=
  if D.joined e π then X e.val.1 - X e.val.2 else 1

def multiplier (π : Part s) (K : Type*) [CommRing K] : Pol K s :=
  if D.joined e π then color (D.c e.val.1) - color (D.c e.val.2) else 1

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem factor_spec (π : Part s) :
    D.identify K (D.factorAt e π K) = D.multiplier e π K := by
  unfold factorAt multiplier
  split
  · rw [map_sub,identify,aeval_X,aeval_X]
  · exact map_one _

namespace Rise

variable {D e} (h : Rise D B e)
include h

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem ratio (π σ : Part s) (le : σ ≤ π) :
    offset D.c D.b π σ K * D.factorAt e π K =
      offset B.c B.b π σ K * D.factorAt e σ K := by
  let f (t : Pairs T) : MvPolynomial T K :=
    if Split π σ (D.c t.val.1) (D.c t.val.2) ∧ t = e then X t.val.1 - X t.val.2 else 1
  have hp : offset B.c B.b π σ K = offset D.c D.b π σ K * ∏ t, f t := by
    rw [offset,offset,h.col,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t _
    by_cases hs : Split π σ (D.c t.val.1) (D.c t.val.2)
    · by_cases ht : t = e
      · subst t
        simp [f,hs,h.amount,pow_succ]
      · simp [f,ht,h.amount]
    · simp [f,hs]
  have hf : ∏ t, f t = f e := Finset.prod_eq_single_of_mem e (Finset.mem_univ _)
    (fun t _ ht => by simp [f,ht])
  rw [hp,hf,mul_assoc]
  have aux : D.joined e σ → D.joined e π := fun h' => le h'
  by_cases hs : D.joined e σ
  · have hp' := aux hs
    unfold joined at hs hp'
    simp [factorAt,f,joined,Split,hs,hp']
  · unfold joined at hs
    by_cases hp' : π (D.c e.val.1) (D.c e.val.2) <;> simp [factorAt,f,joined,Split,hs,hp']

omit [Fintype L] in
theorem weights (π : Part s) (a : g.Tableau A) :
    D.w A π a = B.w A π a + if D.joined e π then 1 else 0 := by
  let f := fun t : Pairs T => if t = e then (if D.joined e π then 1 else 0 : ℕ) else 0
  have he : ∑ t, f t = if D.joined e π then 1 else 0 := by simp [f]
  rw [← he,w,w,exponent,exponent,← Finset.sum_add_distrib,h.col]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t = e
  · subst t
    have hv := (B.ok e).trans (g.lower a.property.vert e)
    by_cases hs : D.joined e π
    · rw [h.amount,ite_eq_left rfl] at hv
      unfold joined at hs
      simp [f,h.amount,joined,hs]
      omega
    · unfold joined at hs
      simp [f,joined,hs]
  · simp [h.amount,ht,f]

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
