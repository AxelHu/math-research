import EvenCotangentTop.SevenRows

/-! Check the actual divisors in all five interpolation equations and
the signs in the four substitutions, including the two zero terms
in the final row. -/

namespace EvenCotangentTop.Seven

def finalDenom (π : Nat → Nat) (x : Nat) : Nat :=
  let diff := fun j => if x = j then 1 else sub7 (π j) (π x)
  diff 4 ^ 2 * diff 0 * diff 1 * diff 2 * diff 5 * diff 6 % 7

def substitution (π : Nat → Nat) (d h x : Nat) : Bool :=
  let a := denom π d h x
  let b := denom π d h 2
  a != 0 && b != 0 && (a * solveAtTwo π d h x + b) % 7 == 0

def units (row : Nat) : Bool :=
  let π := label row
  [5,6].all (fun d => [0,1].all fun h => [h,2,3].all fun x => substitution π d h x) &&
  [0,1,2,5,6].all fun x => (finalDenom π x * finalWeight π x) % 7 == 1

theorem units_test : every units 48 = true := by decide +kernel

/-- In the first four equations, solving at 2 multiplies each other
value by minus its inverse denominator times the denominator at 2. -/
theorem substitution_checked {r d h x : Nat} (hr : r < 48)
    (hd : d ∈ [5,6]) (hh : h ∈ [0,1]) (hx : x ∈ [h,2,3]) :
    denom (label r) d h x ≠ 0 ∧ denom (label r) d h 2 ≠ 0 ∧
    (denom (label r) d h x * solveAtTwo (label r) d h x + denom (label r) d h 2) % 7 = 0 := by
  have hs := (every_iff _ _).mp units_test r hr
  simp only [units, Bool.and_eq_true, List.all_eq_true] at hs
  have he := hs.1 d hd h hh x hx
  simp only [substitution, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at he
  exact ⟨he.1.1, he.1.2, he.2⟩

theorem final_checked {r x : Nat} (hr : r < 48) (hx : x ∈ [0,1,2,5,6]) :
    (finalDenom (label r) x * finalWeight (label r) x) % 7 = 1 := by
  have hs := (every_iff _ _).mp units_test r hr
  simp only [units, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hs
  exact hs.2 x hx

end EvenCotangentTop.Seven
