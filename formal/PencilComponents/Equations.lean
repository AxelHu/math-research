import PencilComponents.Universal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-! The normalized equations for the square of a binary cubic,
their functoriality and the quotient by all seven coefficients. -/
noncomputable section
namespace PencilComponents.Cubic
open MvPolynomial

def equations {R : Type*} [CommRing R] (x : Fin 4 → R) : Fin 7 → R :=
  ![x 0*x 0, x 0*x 1, x 1*x 1 + 2*x 0*x 2, x 0*x 3 + x 1*x 2,
    x 2*x 2 + 2*x 1*x 3, x 2*x 3, x 3*x 3]

theorem vanishing {R : Type*} [CommRing R] (x : Fin 4 → R) :
    (∀ i, equations x i = 0) ↔ Relations (x 0) (x 1) (x 2) (x 3) := by
  constructor
  · intro h
    refine ⟨h 0, h 1, ?_, ?_, ?_, h 5, h 6⟩
    · exact eq_neg_of_add_eq_zero_left (h 2)
    · exact eq_neg_of_add_eq_zero_right (h 3)
    · exact eq_neg_of_add_eq_zero_left (h 4)
  · rintro ⟨aa, ab, bb, bc, cc, cd, dd⟩ i
    fin_cases i <;> simp [equations, aa, ab, bb, bc, cc, cd, dd]

variable (K : Type*) [CommRing K]

abbrev Polys := MvPolynomial (Fin 4) K

def ideal : Ideal (Polys K) := Ideal.span (Set.range (equations X))

abbrev Quot := Polys K ⧸ ideal K

def vars : Fin 4 → Quot K := Ideal.Quotient.mkₐ K (ideal K) ∘ X

theorem map_equations {R : Type*} [CommRing R] [Algebra K R]
    (f : Polys K →ₐ[K] R) (i : Fin 7) :
    f (equations X i) = equations (f ∘ X) i := by
  fin_cases i <;> simp [equations, two_mul]

theorem vars_relations : Relations (vars K 0) (vars K 1) (vars K 2) (vars K 3) := by
  apply (vanishing (vars K)).mp
  intro i
  rw [vars, ← map_equations, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

open Model

def gens : Fin 4 → Model K := ![A K, B K, C K, D K]

def representation : Polys K →ₐ[K] Model K := aeval (gens K)

theorem rep_x (i : Fin 4) : representation K (X i) = gens K i := aeval_X _ _

theorem vanishes : ideal K ≤ RingHom.ker (representation K) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  change representation K (equations X i) = 0
  rw [map_equations]
  have eq : representation K ∘ X = gens K := funext (rep_x K)
  rw [eq]
  exact (vanishing (gens K)).mpr (satisfies K) i

def forward : Quot K →ₐ[K] Model K :=
  Ideal.Quotient.liftₐ _ (representation K) (fun _ h => vanishes K h)

def backward : Model K →ₐ[K] Quot K := (vars_relations K).lift K

@[simp] theorem on_vars (i : Fin 4) : forward K (vars K i) = gens K i :=
  rep_x K i

@[simp] theorem on_gens (i : Fin 4) : backward K (gens K i) = vars K i := by
  obtain ⟨ha,hb,hc,hd⟩ := (vars_relations K).lift_generators K
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

end PencilComponents.Cubic
