module
public import PriceTriangle.Area

/-!
# Exact price in the Euclidean plane

All auxiliary sites and all joint scalar readings are optimized
simultaneously. The cost here is the integral of the rank increments
for the four classes of lines, times the logarithm of the field size.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle.Euclidean
open Module

/-- The Fermat distance sum above half the perimeter, minimized over
all sites in the complex plane. -/
def kappa (A B C : ℂ) : ℝ := sInf (Set.range (excessAt A B C))

variable {A B C : ℂ}

theorem minimum (hn : area A B C ≠ 0) :
    IsLeast (Set.range (excessAt A B C))
      ((vertex A).fermat (vertex B) (vertex C)) := by
  constructor
  · obtain ⟨u,v,w,_,_,_,_,he⟩ := ((vertex A).minimizes_fermat (vertex B) (vertex C)).1
    rw [distance_gap] at he
    exact ⟨_,he⟩
  rintro _ ⟨Z,rfl⟩
  obtain ⟨u,v,w,hs,rfl⟩ := all_sites hn Z
  rw [← distance_gap]
  exact Projection.fermat_le _ _ _ hs

theorem kappa_pos (hn : area A B C ≠ 0) : 0 < kappa A B C := by
  obtain ⟨Z,hZ⟩ := (minimum hn).1
  rw [kappa,(minimum hn).csInf_eq,← hZ]
  exact excessAt_pos hn Z

/-- Joint certificate prices for the elementary tensor over the prime
field. An original letter has two scalar coordinates in each of the r
planes, independently for all n copies. Arbitrary local phase functions
are allowed, and the auxiliary sites range over the whole plane. -/
def costs (A B C : ℂ) (p n r : ℕ) [Fact p.Prime] : Set ℝ :=
  let K := ZMod p
  let V := Fin n → Fin r → K × K
  { t | ∃ (I : Type) (_ : Fintype I) (a b : I → Dual K V) (g : I → K → Circle)
      (u v w : V → Circle) (S : I → ℂ),
      (∀ x y, productPhase (Fin n) (productPhase (Fin r)
        (elementary (ZMod.toCircle (N := p)))) x y = factors a b g u v w x y) ∧
      t = (vertex A).cutPrice (vertex B) (vertex C) (vertex ∘ S) a b * Real.log p }

theorem costs_eq (hn : area A B C ≠ 0) (p n r : ℕ) [Fact p.Prime] :
    costs A B C p n r = (vertex A).costs (vertex B) (vertex C) p n r := by
  ext t
  constructor
  · rintro ⟨I,fi,a,b,g,u,v,w,S,hf,ht⟩
    refine ⟨I,fi,a,b,g,u,v,w,vertex ∘ S,hf,?_,ht⟩
    intro i
    obtain ⟨x,y,z,hs,he⟩ := all_sites hn (S i)
    exact ⟨x,y,z,hs,by rw [Function.comp_apply,he,affine_eq]⟩
  rintro ⟨I,fi,a,b,g,u,v,w,S,hf,hs,ht⟩
  have hv (i : I) : ∃ z : ℂ, S i = vertex z := by
    obtain ⟨x,y,z,_,he⟩ := hs i
    exact ⟨x • A + y • B + z • C,by rw [he,affine_eq]⟩
  choose Z hZ using hv
  rw [show S = vertex ∘ Z from funext hZ] at ht
  exact ⟨I,fi,a,b,g,u,v,w,Z,hf,ht⟩

/-- Sharp, attained minimum at every block length. -/
theorem exact_price (hn : area A B C ≠ 0) (p n r : ℕ) [Fact p.Prime] :
    IsLeast (costs A B C p n r) ((n : ℝ) * r * kappa A B C * Real.log p) := by
  rw [costs_eq hn,kappa,(minimum hn).csInf_eq]
  exact Projection.optimum _ _ _ _ _ _

end PhasePrices.Triangle.Euclidean
