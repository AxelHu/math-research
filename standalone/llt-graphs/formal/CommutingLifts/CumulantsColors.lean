module
public import CommutingLifts.CumulantsFactors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Normalization before arbitrary color specialization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Differences

open MvPolynomial

variable {V K : Type*} [DecidableEq V] [CommRing K] (a b : V)

/-- Identify two variables. -/
def merge : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  aeval fun v => if v = a then X b else X v

@[simp] theorem apply_X (v : V) :
    merge a b (X v : MvPolynomial V K) = if v = a then X b else X v := aeval_X _ _

theorem remainder (p : MvPolynomial V K) :
    X a - X b ∣ p - merge a b p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [merge]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p v hp =>
    rw [map_mul]
    have hx : X a - X b ∣ X v - merge a b (X v : MvPolynomial V K) := by
      by_cases hv : v = a <;> simp [hv]
    have hsum := dvd_add (dvd_mul_of_dvd_left hp (X v))
      (dvd_mul_of_dvd_right hx (merge a b p))
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at hsum

theorem criterion (p : MvPolynomial V K) :
    X a - X b ∣ p ↔ merge a b p = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [map_mul, map_sub, apply_X, apply_X]
    by_cases hb : b = a <;> simp [hb]
  · intro h
    simpa only [h, sub_zero] using remainder a b p

variable [IsDomain K]

theorem prime (hne : a ≠ b) : Prime (X a - X b : MvPolynomial V K) := by
  refine ⟨sub_ne_zero.mpr (fun he => hne (X_injective he)), ?_, ?_⟩
  · intro hu
    have hzero := (criterion a b (X a - X b : MvPolynomial V K)).mp dvd_rfl
    have h := hu.map (merge a b)
    rw [hzero] at h
    exact not_isUnit_zero h
  · intro p q
    rw [criterion, map_mul, mul_eq_zero, criterion, criterion]
    exact id

theorem separate (c d : V) (hab : a ≠ b) (hcd : c ≠ d)
    (hd : (a,b) ≠ (c,d)) (hr : (a,b) ≠ (d,c)) :
    IsRelPrime (X a - X b : MvPolynomial V K) (X c - X d) := by
  rw [(prime a b (K := K) hab).irreducible.isRelPrime_iff_not_dvd,
    criterion, map_sub, apply_X, apply_X, sub_eq_zero]
  intro he
  split_ifs at he <;> have := X_injective he <;> grind


end Differences

namespace ColorTable

open MvPolynomial PairTable Restrictions Coordinate

variable {I V K : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]
  [CommRing K] [IsDomain K] {s : ℕ}

abbrev Pairs (V : Type*) [LinearOrder V] := {p : V × V // p.1 < p.2}

structure Counts (I V : Type*) [LinearOrder V] (s : ℕ) where
  col : V → Clr s
  inv : I → Pairs V → ℕ
  shift : Pairs V → ℕ
  small : ∀ i e, shift e ≤ inv i e

namespace Counts

variable (T : Counts I V s)

def edges (K : Type*) [CommRing K] [IsDomain K] :
    Data (MvPolynomial V K) s I (Pairs V) where
  left e := T.col e.val.1
  right e := T.col e.val.2
  z e := X e.val.1 - X e.val.2
  ne e := sub_ne_zero.mpr (fun h => e.property.ne (X_injective h))
  separated e f h := by
    apply Differences.separate _ _ _ _ e.property.ne f.property.ne
    · intro he
      exact h (Subtype.ext he)
    · intro he
      have he₁ : e.val.1 = f.val.2 := congrArg Prod.fst he
      have he₂ : e.val.2 = f.val.1 := congrArg Prod.snd he
      have he' := e.property
      rw [he₁, he₂] at he'
      exact lt_asymm f.property he'
  shift := T.shift
  inv := T.inv
  small := T.small

def identify (K : Type*) [CommRing K] : MvPolynomial V K →+* Pol K s :=
  (aeval fun i => color (T.col i)).toRingHom

theorem equation (e : Pairs V) :
    T.identify K ((T.edges K).z e) =
      color ((T.edges K).left e) - color ((T.edges K).right e) := by
  change aeval (fun i => color (K := K) (T.col i))
    (X (R := K) e.val.1 - X e.val.2) = color (T.col e.val.1) - color (T.col e.val.2)
  rw [map_sub, aeval_X, aeval_X]

variable [UniqueFactorizationMonoid K] (L : (T.edges K).Rows)

def family : System K s I := L.restrictions (T.identify K) T.equation

theorem exact (i : ℕ) (hi : i ≠ s)
    (v : (T.family L).diagram.Vec (i+1))
    (hv : (T.family L).diagram.boundary (i+1) v = 0) :
    ∃ u, v = (T.family L).diagram.boundary i u :=
  (T.family L).outside_top i hi v hv

end Counts
end ColorTable

end Cumulants

end
end CommutingLifts
