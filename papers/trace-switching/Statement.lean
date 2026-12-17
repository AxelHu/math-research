import TraceSwitching

/-! External statements for the selected carry, coefficient and
missing-interval checks. The proof of the full trace theorem is in the paper. -/

namespace TraceSwitchingChecks
open TraceSwitching Polynomial

variable {I : Type*} [Fintype I]

theorem odd_digit (s : Equiv.Perm I) (cycle : ∀ x y, ∃ n : ℕ, (s^[n]) x = y)
    {h : ℤ} (ht : 1 ≤ h) (v c : I → ℤ)
    (bound : ∀ i, -h ≤ v i ∧ v i ≤ h)
    (ends : ∀ i j, v i = -h → 0 < v (s i) → v j = h → v (s j) < 0 →
      s i = j ∨ s j = i)
    (sum : ∑ i, c i = 0)
    (budget : ∑ i, |v i + (2*h+1)*c i - c (s.symm i)| ≤ ∑ i, |v i|) :
    ∀ i, c i = 0 :=
  isolated s cycle ht v c bound ends sum budget

theorem even_digit (p : Equiv.Perm I)
    (t : ℤ) (ht : 2 ≤ t) (v c : I → ℤ)
    (bound : ∀ i, -t ≤ v i ∧ v i ≤ t)
    (two : ∑ i, bonus t (v i) = 2)
    (budget : ∑ i, |v i + 2*t*c i - c (p i)| ≤ ∑ i, |v i|) (j : I) :
    c j = 0 ∨ (c j = 1 ∧ v j ≤ 1-t) ∨ (c j = -1 ∧ t-1 ≤ v j) :=
  restriction p t ht v c bound two budget j

variable {F : Type*} [Field F]

theorem pure_power (h r : F) (s : 2*h+1 = 0) (b : 2*r = h*(h-1))
    (c : r^2 = r*h^2) : (3 : F) = 0 :=
  pure h r s b c

theorem unpaired [CharP F 3] (a b c d : F) (s : ℕ) (perm : a*d+b*c = 0) :
    let h := (3^(s+2)-1)/2
    ((C a * X + C b)^(h-1) * (C c * X + C d)^(h+1)).coeff (h+1) = 0 :=
  tied_coefficient a b c d _ (ternary_digit s).2 (ternary_digit s).1 perm

theorem over_three (A t C D : F) (hA : A ≠ 0) (ht : t ≠ 0)
    (p : (3 : F) = 0) (order : A^242 = 1)
    (first : (A*t)*(A*t)^3 + C*A^3 = 0)
    (second : C*C^3 + D*(A*t)^3 = 0)
    (iso : A*A^9 + C*D^9 = 0)
    (sum : 2*((A*t)*C^3 + D*A^3)+(A*t)^162 = 0) : False :=
  last_field A t C D hA ht p order first second iso sum

theorem large_word (q d j a b c f : ℤ) (hq : 8 ≤ q) (hd : q ≤ 2*d ∧ 2*d ≤ q+1)
    (hj : q-d ≤ j ∧ j ≤ 2*q-2*d-3)
    (A : d ≤ a ∨ a ≤ d+1-q)
    (B : d ≤ b ∨ b ≤ d+1-q)
    (C : d ≤ c ∨ c ≤ d+1-q)
    (F : j ≤ f ∨ f ≤ j+1-q) : ¬ Fits q a b c f :=
  gap q d j a b c f hq hd hj A B C F

theorem switched (ξ y : F) (hξ : ξ ≠ 0) (hy : y ≠ 0) (φ : F → F)
    (linear : ∀ x z, φ (-(φ x)*z) = -(φ x)*φ z) :
    (∃ x : F, x ≠ 0 ∧ x*y+ξ*φ x = 0) ↔ φ (ξ/y) = -1 :=
  TraceSwitching.kernel ξ y hξ hy φ linear

end TraceSwitchingChecks
