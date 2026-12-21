import DependentRotations.WeakVelocityGroup

/-!
# The exact increment of a two-commutator product
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {a b c g : ℕ → K} {s t : ℕ → ℝ}

def moves (a b u v : K) : K := ⁅a,u⁆ * ⁅b,v⁆

theorem moves_increment (a b u v p q : K) :
    moves a b (u*p) (v*q) * (moves a b u v)⁻¹ =
    ((⁅a,u⁆*u) * ⁅a,p⁆ * (⁅a,u⁆*u)⁻¹) *
    ((moves a b u v * v) * ⁅b,q⁆ * (moves a b u v * v)⁻¹) := by
  simp only [moves,commutatorElement_def]
  group

theorem Small.conj (hx : Small ρ a) (hg : Small ρ g) :
    Small ρ (fun i => g i*a i*(g i)⁻¹) := (hg.mul hx).mul hg.inv

theorem increment {u v p q : ℕ → K} {A B U V : Op}
    (ha : Small ρ a) (hb : Small ρ b) (hu : Small ρ u) (hv : Small ρ v)
    (hp : Small ρ p) (hq : Small ρ q)
    (hA : Velocity ρ s a A) (hB : Velocity ρ s b B)
    (hU : Velocity ρ t p U) (hV : Velocity ρ t q V) :
    Velocity ρ (fun i => s i * t i)
      (fun i => moves (a i) (b i) (u i*p i) (v i*q i) * (moves (a i) (b i) (u i) (v i))⁻¹)
      (adj A U + adj B V) := by
  have h₁ := (ha.commutator hu).mul hu
  have h₂ := ((ha.commutator hu).mul (hb.commutator hv)).mul hv
  have h₃ := (hA.commutator hU ha hp).conj h₁
  have h₄ := (hB.commutator hV hb hq).conj h₂
  simp only [moves_increment]
  exact h₃.mul h₄ ((hb.commutator hq).conj h₂)

end DependentRotations.Mixing.Two
