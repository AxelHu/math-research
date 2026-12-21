import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The eight clauses of the Klein game

The two elements of the first coordinate distinguish even and odd rows.
As in Table 1 of Tang et al., the only negative row is O₀.
-/

noncomputable section
namespace KleinGame

abbrev Q := Fin 4
abbrev Row := Bool × Q
abbrev Basis := Q → Q
abbrev Site := Matrix Q Q ℂ

def xor (g a : Q) : Q := ⟨g.val ^^^ a.val, by
  have hg : g.val < 2^2 := g.isLt
  have ha : a.val < 2^2 := a.isLt
  exact Nat.xor_lt_two_pow hg ha⟩

def ask (x : Row) (a : Q) : Q :=
  if x.1 then xor x.2 a else x.2

def target (x : Row) : ℂ := if x = (true,0) then -1 else 1

/-- Coordinate formula for the fourfold tensor product. -/
def rowMatrix (M : Q → Q → Site) (x : Row) : Matrix Basis Basis ℂ :=
  Matrix.of fun v u => ∏ a, M a (ask x a) (v a) (u a)

def Perfect (M : Q → Q → Site) (ψ : Basis → ℂ) : Prop :=
  (∀ a s, (M a s).IsHermitian ∧ M a s * M a s = 1) ∧
  (∑ u, star (ψ u) * ψ u) = 1 ∧
  ∀ x, (rowMatrix M x).mulVec ψ = target x • ψ

def Equatorial : Prop :=
  ∃ z : Q → Q → ℂ, ∀ x, ∏ a, z a (ask x a) = target x

theorem table_even (g a : Q) : ask (false,g) a = g := rfl

theorem table_odd : ∀ g a : Q, xor (xor g a) a = g := by decide

theorem no_equatorial : ¬ Equatorial := by
  rintro ⟨z, hz⟩
  have he : (∏ g : Q, target (false, g)) = ∏ g : Q, target (true, g) := by
    simp_rw [← hz]
    rw [Finset.prod_comm, Finset.prod_comm (f := fun g a => z a (ask (true,g) a))]
    apply Finset.prod_congr rfl
    intro a _
    let e : Equiv.Perm Q := ⟨fun g => xor g a, fun g => xor g a,
      fun g => table_odd g a, fun g => table_odd g a⟩
    exact Fintype.prod_equiv e _ _ (fun g => congrArg (z a) (table_odd g a).symm)
  have h₁ : (∏ g : Q, target (false, g)) = 1 := by simp [target]
  have h₂ : (∏ g : Q, target (true, g)) = -1 := by simp [target]
  rw [h₁, h₂] at he
  norm_num at he

end KleinGame
