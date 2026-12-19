import MarkedSecants

open MarkedSecants

variable {G a δ v : ℕ}

example (hg : 0 < G) (ha : 0 < a) :
    G * ((G-1).choose a - (G-1).choose (a-1)) - G.choose a =
      (a+1) * (G.choose (a+1) - G.choose a) :=
  marked_intersection hg ha

example (ha : 0 < a) (h : 2*a ≤ G) (hd : 0 < δ)
    (hc : δ ∣ G.choose a) (he : δ ∣ alpha G a)
    (counts : δ * v = (a+1) * (G.choose (a+1) - G.choose a)) :
    v = (G-2*a-1) * (G / G.gcd (2*a)) * ((G.choose a).gcd (alpha G a) / δ) :=
  mark_factor ha h hd hc he counts

example {m : ℤ} (ha : 0 < a) (hg : 4*a+7 ≤ G)
    (hd : 0 < δ) (hc : δ ∣ G.choose a) (he : δ ∣ alpha G a)
    (counts : δ * v = (a+1) * completions G a)
    (test : m * ((G : ℤ)-a-1) ≤ (2*G-2+2*(G-(a : ℤ))) * (G-2*(a : ℤ)-1)) :
    (G-2*a-1) * (G / G.gcd (2*a)) ∣ v ∧ m - 2*(G-2*(a : ℤ)-1) < v :=
  distinct_marks ha hg hd hc he counts test

example {N j : ℕ} {b m R : ℤ} (hn : 2 ≤ N) (hj : 2 ≤ j)
    (test : m*((N : ℤ)-1) ≤ b*R*((j : ℤ)-1))
    (deg : 0 ≤ (j : ℤ) * ((N-1).factorial : ℤ) * m -
      2*b*(j.choose 2 : ℤ)*R*((N-2).factorial : ℤ)) :
    m*((N : ℤ)-1) = b*R*((j : ℤ)-1) :=
  slope_forced hn hj test deg

example {P : Type*} [AddCommGroup P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L K : P) (e : Equiv.Perm ι) {i k l : ι} {j : ℕ} {c b R m : ℤ}
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (hj : 2 ≤ j) (hb : 1 ≤ b) (ha : 0 ≤ c)
    (ram : R = 4*((Fintype.card ι : ℤ)-1) + 2*(c+1))
    (test : m*((Fintype.card ι : ℤ)-1) ≤ b*R*((j : ℤ)-1))
    (finite : ∀ (n : ℤ), 0 < n → ∀ B : P, Set.Finite {A : P | n • A = B}) :
    Set.Finite {A : P |
      (j : ℤ) • (((orderings e {i,k}).card : ℤ) • (m • A - L)) -
        (b*(j.choose 2 : ℤ)) • ((2*((orderings e {i,k,l}).card : ℤ)) •
          ((R-4) • A - (2 : ℤ) • K)) = 0} :=
  finite_ordered_pencils L K e hik hil hkl hj hb ha ram test finite

example {e g : ℤ} (he : 9 ≤ e) (ho : e % 2 = 1)
    (hg : 2*g = (e-1)*(e-2)) :
    let c := (e+1)/6
    let j := g - (e+1)/3
    1 ≤ c ∧ 4*c+7 ≤ g ∧ 2*c+1 ≤ e-4 ∧ 2 ≤ j ∧ j ≤ g-2*c ∧
      e*(2*e-7)*(g-c-1) < (2*g-2+2*(g-c))*(j-1) := by
  obtain ⟨pos, gen, cliff, low, high, gap⟩ := odd_plane he ho hg
  exact ⟨pos, gen, cliff, low, high, sub_pos.mp gap⟩
