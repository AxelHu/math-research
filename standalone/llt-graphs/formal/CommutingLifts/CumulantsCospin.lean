module
public import CommutingLifts.CumulantsRegionalMinimum

/-!
# Blockwise cospin and exact division by every admissible shift
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Blocks Alternant Polynomial
open scoped Classical
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ} {p : T → Prop}

def inversions (u : g.Region p → L) := ∑ z : Pairs (Subtype p), g.localInv u z

def offset (p : T → Prop) (b : Pairs T → ℕ) :=
  ∑ z : Pairs (Subtype p), b (Blocks.forget z)

/-- The true minimum used by the cospin normalization for a block. -/
theorem min_block (p : T → Prop) :
    IsLeast {k | ∃ u : g.Region p → ℕ, g.legal u ∧ g.inversions u = k}
      (offset p g.minimum) := by
  refine ⟨⟨_,g.legal_level p,?_⟩,?_⟩
  · exact sum_congr rfl fun z _ => (g.localInv_eq _ z).trans (g.inv_eq _ _).symm
  · rintro _ ⟨u,hu,rfl⟩
    exact sum_le_sum fun z _ => (g.regional_minimum z).2 ⟨u,hu,rfl⟩

def unshifted (p : T → Prop) (n : ℕ) :=
  enumerate (fun u : g.Region p → Fin n =>
    if g.legal u then (X : ℤ[X]) ^ g.inversions u else 0)

namespace Setting
variable {g} (D : g.Setting s)

theorem subtract [Fintype L] {u : g.Region p → L} (hu : g.legal u) :
    D.count u + offset p D.b = g.inversions u := by
  rw [count,offset,← sum_add_distrib]
  exact sum_congr rfl fun z _ => Nat.sub_add_cancel ((D.ok _).trans (g.region_bound hu z))

theorem llt_shift (p : T → Prop) (n : ℕ) :
    g.unshifted p n = MvPolynomial.C ((X : ℤ[X]) ^ offset p D.b) * D.llt p n := by
  rw [unshifted,llt,enumerate,enumerate,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [MvPolynomial.C_mul_monomial,term]
  by_cases h : g.legal u
  · rw [ite_eq_left h,ite_eq_left h,← pow_add,add_comm,D.subtract h]
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

end Setting
end Grid

end Cumulants

end
end CommutingLifts
