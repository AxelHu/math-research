module
public import CommutingLifts.BicumulantsEuler

/-!
# Support bound independent of the two degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Chains Coordinate Matrix Restrictions
namespace Cover

variable {s : ℕ} {I K : Type*} [Fintype I] [Field K] (F : Cover K s I)
variable (A : Scale s) (w : Part s → I → Bi) (d : Bi)

open MvPolynomial Finset
attribute [local instance] ChainWeight.partType ChainWeight.cellType

theorem top_closed (v : F.diagram.Vec (s+1)) :
    F.diagram.boundary (s+1) v = 0 :=
  F.above_top (s+1) (by omega) _

theorem high_bound (ha : F.Away) :
    ∃ N : ℕ, ∀ m : Fin s →₀ ℕ, N < m.degree → ∀ a : K, ∀ v : F.diagram.Vec (s+1),
      monomial m a • v ∈ LinearMap.range (F.diagram.boundary s) := by
  choose r hr using F.nilpotent ha
  refine ⟨∑ i, r i,?_⟩
  intro m hm a v
  have hbig : ∃ i, r i < m i := by
    by_contra! hn
    rw [Finsupp.degree_eq_sum] at hm
    exact hm.not_ge (Finset.sum_le_sum (fun i _ => hn i))
  obtain ⟨i,hi⟩ := hbig
  have hd : X i ^ r i ∣ monomial m a := by
    rw [monomial_eq,Finsupp.prod]
    apply dvd_mul_of_dvd_right
    exact (pow_dvd_pow (X i) hi.le).trans
      (Finset.dvd_prod_of_mem (fun j => X j ^ m j)
        (Finsupp.mem_support_iff.mpr (by omega : m i ≠ 0)))
  obtain ⟨q,hq⟩ := hd
  obtain ⟨t,ht⟩ := hr i s (q • v) (F.top_closed _)
  exact ⟨t,by rw [hq,mul_smul]; exact ht.symm⟩

theorem finite_polynomial (ha : F.Away) :
    ∃ N : ℕ, ∀ d, N < total d → ∀ x : Term A w d K (s+1),
      F.push A w d (s+1) x ∈ LinearMap.range (F.diagram.boundary s) := by
  obtain ⟨N,hN⟩ := F.high_bound ha
  let M := Finset.univ.sup (fun p => Finset.univ.sup (fun i => total (w p i)))
  refine ⟨M+N,?_⟩
  intro d hd x
  let v := F.push A w d (s+1) x
  let : Fintype (F.diagram.slot (s+1)) :=
    inferInstanceAs (Fintype ((l : Cell (Part s) (s+1)) × I))
  have hv : ∑ e, v e • (Pi.single e 1 : F.diagram.Vec (s+1)) = v := by
    rw [← Finset.univ_sum_single v]
    simp only [Finset.univ_sum_single,← Pi.single_smul,smul_eq_mul,mul_one]
  change v ∈ _
  rw [← hv]
  apply Submodule.sum_mem
  intro e _
  let a := w (e.1.val.headD ⊤) e.2
  have hle : total a ≤ M :=
    (Finset.le_sup (f := fun i => total (w (e.1.val.headD ⊤) i))
      (mem_univ (show I from e.2))).trans
      (Finset.le_sup (f := fun p => Finset.univ.sup (fun i => total (w p i))) (mem_univ _))
  change (A.build a d (fun m => x ⟨e.1,e.2,m⟩)) • _ ∈ _
  rw [Scale.build,LinearMap.sum_apply,Finset.sum_smul]
  apply Submodule.sum_mem
  intro m _
  have he := congrArg total m.property.2
  rw [total_add,Scale.total_mass] at he
  exact hN m.val (by omega) _ _

theorem finite_support (ha : F.Away) (h : F.Graded A w) :
    ∃ N : ℕ, ∀ d, N < total d → Subsingleton (F.Top A w d) := by
  obtain ⟨N,hN⟩ := F.finite_polynomial A w ha
  refine ⟨N,?_⟩
  intro d hd
  have zero (z : F.Top A w d) : z = 0 := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u,hu⟩ := hN d hd x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨F.pull A w d s u,by rw [← F.descends A w d h,hu,F.recover]⟩
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

end Cover

end Bicumulants

end
end CommutingLifts
