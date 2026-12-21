import HighDegree

/-! Executable statements for selected parts of preprint 309.
The geometric covering arguments and computer-assisted classifications are
given in the paper. This file checks interfaces without redoing the searches. -/

open HighDegree

section Symmetry

example {m e h : ℕ} (hm : 3 ≤ m) (odd : ¬ 2 ∣ e) (hh : 1 < h)
    (f : Fin m → ℕ) (hle : ∀ i, f i ≤ e)
    (cycles : ∀ i, h ∣ e - f i) (small : ∑ i, f i ≤ 2)
    (proper : h < e) :
    h ∣ e ∧ (∀ i, f i = 0) ∧ h * e.minFac ≤ e := by
  obtain ⟨divides, free⟩ := Symmetry.fixed_free hm odd hh f hle cycles small
  exact ⟨divides, free, Symmetry.order_bound divides proper⟩

end Symmetry

section Split

open Polynomial Coefficients ThreeValues

example {R : Type*} [CommRing R] [IsDomain R]
    {z B D a b u v u₀ v₀ : R} (hp : Prime z) (n : ℕ)
    (hb : ¬ z ∣ B) (hd : ¬ z^(n+1) ∣ D)
    (hs : z^(2*n+2) ∣ B*D*(a*u+b*v))
    (hu : z^(n+2) ∣ u-u₀) (hv : z^(n+2) ∣ v-v₀) :
    z^(n+2) ∣ a*u₀+b*v₀ :=
  FourValues.transfer hp n hb hd hs hu hv

variable {K : Type*} [Field K]

example {p r s : ℕ} [CharP K p] (hr : 0 < r) (hrp : r < p) (hs : 0 < s) (hsp : s < p)
    (h : ((r : K)-1) / (r : K) = ((s : K)-1) / (s : K)) : r = s :=
  Descent.same_index hr hrp hs hsp h

variable [CharP K 29]

example : poly K zeros = poly K other + C 5 * poly K poles ∧
    poly K jac = derivative (poly K zeros) * poly K poles -
      poly K zeros * derivative (poly K poles) :=
  ⟨(split_fibers K).2.2.2, jacobian K⟩

example (x : K) (hx : (poly K jac).eval x = 0) :
    (poly K poles).eval x ≠ 0 ∧ (derivative (poly K jac)).eval x ≠ 0 ∧
    (poly K recover).eval ((poly K zeros).eval x / (poly K poles).eval x) = x :=
  ⟨(simple hx).1, (simple hx).2, ThreeValues.inverse hx⟩

example {x y : K} (hx : (poly K jac).eval x = 0) (hy : (poly K jac).eval y = 0)
    (h : value x = value y) : x = y :=
  ThreeValues.distinct hx hy h

end Split

section Lifted

open Twelve

variable {K : Type*} [CommRing K] (w : K) (hw : w^4 - w^2 + 1 = 0)

include hw in
example (d : ℕ) (u v : K) (k : Fin 12) (h : u^d = w^k.val * v^d) (j : Fin 4) :
    lift w d (X (pi k j)) u v = lift w d (Y j) u v :=
  lift_matched w hw d u v k h j

include hw in
example (i j : Fin 4) :
    fourProducts w X i j - fourProducts w Y i j =
      pattern (18*(1+w)^2) (18*(1+w)^2*w^4) i j :=
  defect_matrix w hw i j

end Lifted

section Recurrence

open Gaps

example {K : Type*} [Field K] (d : K) (n L : ℕ) (u : ℕ → K)
    (step : ∀ i < n, u (i+1) * b d (2*i) = u i * a d (2*i))
    (safe : ∀ i < L, b d (-1+2*i) ≠ 0)
    (inj : ∀ i ≤ n, ∀ j ≤ n, (2*i : K) = 2*j → i = j)
    (S : Finset ℕ) (hits : ∀ i ∈ S, i ≤ n ∧ u i = 1) :
    S.card ≤ L*(2*L) + (n+L+1)/(L+1) :=
  exceptional_bound d n L u step safe inj S hits

end Recurrence

open Polynomial in
example {K : Type*} [Field K] (p : ℕ) [CharP K p] (f : K[X]) (s : ℕ) (a : K)
    (zero : derivative^[s] f = 0)
    (high : X^s ∣ f.comp (X + C a)) : X^p ∣ f.comp (X + C a) :=
  Frobenius.multiplicity_jump p f s a zero high
