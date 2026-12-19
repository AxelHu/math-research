import SecantCompletions

open SecantCompletions

example {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι)) (S : Finset ι)
    (hcount : C.card = 13200)
    (hsize : ∀ E ∈ C, E.card = 3)
    (hsub : ∀ E ∈ C, E ⊆ S)
    (hpairs : ∀ E ∈ C, ∀ F ∈ C, E ≠ F → (E ∩ F).card < 2) :
    282 ≤ S.card ∧ 85 < S.card := by
  have hc : C.card = Nat.choose 45 3 - Nat.choose 45 2 := by
    rw [hcount]
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  exact trisecant_support C S hc hsize hsub hpairs

example (G a : ℕ) (h : 7*a+5 ≤ G) :
    G.choose a < G.choose (a+1) ∧
    (G.choose (a+1) - G.choose a) * (a+1) = (G - (2*a+1)) * G.choose a :=
  marked_count G a (by omega)

example (e G : ℤ) (he : 9 ≤ e) (hg : 2*G = (e-1)*(e-2)) :
    let a := (e-3)/6
    let q := G-2*a-1
    let N := G-a
    7*a + 5 ≤ G ∧ 2*a + 2 ≤ e-4 ∧
    (6*a+2)*(a+1) < q ∧
    (4*G-4-e)*q < (2*G-2+2*N)*(2*q-N) := by
  exact plane_estimates e G ((e-3)/6) (by omega) (by omega) hg

#check special_bound
#check net_bound
#check eleven_cutoff
