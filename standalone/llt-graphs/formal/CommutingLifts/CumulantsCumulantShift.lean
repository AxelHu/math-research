module
public import CommutingLifts.CumulantsDifferenceSum

/-!
# The normalized difference formula and Schur positivity for forests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

open Polynomial Stock Alternant Finset
attribute [local instance] ChainWeight.partType
variable {l : ℕ}

namespace Setting

variable (D : g.Setting s)

/-- The unique quotient, including at zero letters and for unused colors. -/
def cumulant (l : ℕ) := (D.divides l).choose

theorem normalization (l : ℕ) :
    D.rawLLT l = MvPolynomial.C ((X-1)^s : ℤ[X]) * D.cumulant l :=
  (D.divides l).choose_spec

theorem positive_cumulant (a : Fin l → ℕ) (ha : Antitone a) :
    ∃ p : ℕ[X], schurCoeff a (D.cumulant l) = p.map (Nat.castRingHom ℤ) := by
  obtain ⟨_,_,_,h⟩ := D.llt_cumulant ℚ
  obtain ⟨F,hf,_,_,_,hs,_⟩ := h l
  have he := mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Alternant.nonzero s))
    ((D.normalization l).symm.trans hf)
  obtain ⟨p,hp,_⟩ := hs a ha
  exact ⟨p,by rw [he,hp]⟩

end Setting

namespace Plan
variable (P : g.Plan s n) {t m : ℕ} {Z : g.Plan t m}

theorem difference_cumulant (h : P.Contracts Z) (l : ℕ) :
    difference (fun x => (P.atV x).cumulant l) =
      MvPolynomial.C ((X-1)^m : ℤ[X]) * (Z.atV (final m)).cumulant l := by
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Alternant.nonzero s))
  have hf := difference_map
    (AddMonoidHom.mulLeft (MvPolynomial.C (σ := Fin l) ((X-1)^s : ℤ[X])))
    (fun x => (P.atV x).cumulant l)
  change difference (fun x => MvPolynomial.C ((X-1)^s : ℤ[X]) * (P.atV x).cumulant l) =
    _ * _ at hf
  rw [← hf]
  simp only [← normalization]
  rw [P.differences_raw h,(Z.atV (final m)).normalization,← mul_assoc,← mul_assoc,
    ← map_mul,← map_mul,← pow_add,← pow_add,(P.accounting h).2.2.1,add_comm n t]

theorem forest_positive (h : P.Contracts Z) (h₀ : P.cycleRank = 0)
    (a : Fin l → ℕ) (ha : Antitone a) :
    ∃ p : ℕ[X], schurCoeff a (difference (fun x => (P.atV x).cumulant l)) =
      p.map (Nat.castRingHom ℤ) := by
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := P.graph h
  rw [P.difference_cumulant h,show (X-1 : ℤ[X])^m = 1 by rw [hm,h₀,pow_zero],map_one,one_mul]
  exact positive_cumulant _ a ha

end Plan
end Grid

end Cumulants

end
end CommutingLifts
