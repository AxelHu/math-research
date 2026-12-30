module
public import RankTransport.OrbitLoss
public import RankTransport.Active

/-!
# Sharp odd-characteristic examples with the full rectangular rank table
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K] [Fintype K]

def oneError (I : Type*) [Fintype I] (_ : I) : ℝ := 1 / Fintype.card I

lemma orbit_profile (a : I → I → Bool) (ha : IsUnit (signTable K a).det)
    (hK : (2 : K) ≠ 0) (hI : 2 ≤ Fintype.card I) (p t : ℝ) (ht : t ≤ 1/2) :
    rankAt (evaluations K I) (bestLoss (orbitLaw a)) (halfMass I) p t =
      profileCount (oneError I) (halfMass I) p t := by
  let S := univ.filter (fun r : I → K => bestLoss (orbitLaw a) r ≤ p)
  let T := heavy (halfMass I) t
  let A := rectangle (evaluations K I) S T
  have hT (i : I) : i ∈ T := mem_filter.mpr ⟨mem_univ _,ht⟩
  change A.rank = _
  by_cases hp : 1 / (Fintype.card I : ℝ) ≤ p
  · simp only [profileCount,oneError,halfMass,hp,ht,and_self,filter_true,card_univ]
    apply le_antisymm
    · refine A.rank_le_card_width.trans ?_
      rw [Fintype.card_coe]
      exact card_le_univ T
    let row (i : I) : S := ⟨(signTable K a)⁻¹ i,mem_filter.mpr ⟨mem_univ _,
      (bestLoss_le _ _ _).trans ((orbit_upper a ha hK i).trans hp)⟩⟩
    let col (i : I) : T := ⟨i,hT i⟩
    have hd : A.submatrix row col = (signTable K a)⁻¹ := rfl
    have he := (A.submatrix row col).rank_mul_le_left (signTable K a)
    have hu := A.rank_submatrix_le row col
    have hv := he.trans hu
    rwa [hd,Matrix.nonsing_inv_mul _ ha,Matrix.rank_one] at hv
  have h0 : A = 0 := by
    ext r i
    have hr : r.val = 0 := by
      by_contra hn
      exact hp ((orbit_lower a ha hI r.val hn (modal _ _)).trans (mem_filter.mp r.property).2)
    change r.val i.val = 0
    rw [hr]
    rfl
  rw [h0,Matrix.rank_zero]
  simp [profileCount,oneError,hp,-one_div]

def halfCube (K : Type*) [Field K] [Fintype K]
    (P : (I → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) :=
  cube K P (halfMass I) hn h1 (fun _ => by norm_num [halfMass]) (fun _ => le_rfl)

lemma halfCube_matrix (K : Type*) [Field K] [Fintype K]
    (P : (I → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) :
    (halfCube K P hn h1).matrix = evaluations K I := cube_matrix _ _ _ _ _ _

/-- The witnesses use one fair input in each coordinate, all linear
observations and their actual best targets. Both divergence budgets are
attained by one and the same experiment. -/
theorem odd_attained (K I : Type*) [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    (hK : (2 : K) ≠ 0) (hI : 2 ≤ Fintype.card I) :
    ∃ (P : (I → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1),
      let L := halfCube K P hn h1
      L.atProfile (oneError I) (halfMass I) ∧
        capBudget L.μ L.ν (oddMax (Fintype.card I)) ∧
        quadraticBudget L.μ L.ν (oddMax (Fintype.card I)) := by
  obtain ⟨a,ha⟩ := sign_basis K I hK
  have hp : 0 < Fintype.card I := by omega
  have h1 := orbit_normalized a (orbit_injective a ha) hp
  have hn := orbit_nonneg a
  have hc := orbit_cap a hp
  have hz : 0 < oddMax (Fintype.card I) := by unfold oddMax; positivity
  refine ⟨_,hn,h1,?_,hc,cap_quadratic hc hz hn h1⟩
  intro p t _ _ ht
  rw [halfCube_matrix]
  exact orbit_profile a ha hK hI p t ht

end
end PhasePrices.RankTransport
