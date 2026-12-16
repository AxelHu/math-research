import DicksonSurfaces

/-! The scalar intersection test and real-root test, using standard types only.
For the first, V is the square of the big nef class, N the curve count,
C the intersection table, c the intersection with a nef test class, x and y
the contributions from centering and the remaining ramification. The hypotheses
include the geometric estimates; this is not a statement of log bigness in Lean. -/

namespace CheckedDickson

theorem nef_cost {ι : Type*} (s : Finset ι) (C : ι → ι → ℝ) (A δ b k e a m : ι → ℝ)
    {V N u v c x y : ℝ} (volume : 0 < V) (nef : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (small : u+8*v ≤ 17/50)
    (diag : ∀ i ∈ s, -C i i ≤ ((δ i)^2*(A i-1)/(A i)^2)*b i)
    (mix : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ C i j)
    (phase : ∀ i ∈ s, 1 ≤ A i)
    (main : ∀ i ∈ s, 0 ≤ k i) (bad : ∀ i ∈ s, 0 ≤ e i)
    (bound : ∀ i ∈ s, b i ≤ a i*k i + 2*e i)
    (wmain : ∀ i ∈ s, ((δ i)^2*(A i-1)/(A i)^2)*a i ≤ u*m i)
    (wbad : ∀ i ∈ s, e i ≠ 0 → ((δ i)^2*(A i-1)/(A i)^2) ≤ v)
    (average : ∑ i ∈ s, m i*k i ≤ V)
    (count : ∑ i ∈ s, e i ≤ N) (cover : N ≤ 4*V)
    (cost : y ≤ 2/5*c)
    (index : x^2*V ≤ -(∑ i ∈ s, ∑ j ∈ s, C i j)*c^2) :
    c-(x+y) ≥ c/100 :=
  DicksonSurfaces.aggregate s C A δ b k e a m volume nef hu hv small diag mix phase
    main bad bound wmain wbad average count cover cost index

theorem exceptional_count {N V : ℝ}
    (covers : ∀ B : ℝ, ∃ b h pg irr K : ℝ, B < b ∧
      b*N ≤ h ∧ h = 10+10*pg-8*irr-K ∧ 0 ≤ irr ∧ 2*pg-4 ≤ K ∧ K ≤ b*V) :
    N ≤ 4*V :=
  DicksonSurfaces.many_covers covers

theorem quintic_fiber {x y : ℝ} (h : 2 < x^5 - 5*x^3 + 5*x)
    (eq : x^5 - 5*x^3 + 5*x = y^5 - 5*y^3 + 5*y) : x = y :=
  DicksonSurfaces.real_fiber h eq

#print axioms nef_cost
#print axioms exceptional_count
#print axioms quintic_fiber

end CheckedDickson
