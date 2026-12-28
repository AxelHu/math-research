module
public import CommutingLifts.CumulantsCharacteristic

/-!
# A uniform bound on the support of the actual graded quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System

open Chains Coordinate Matrix Degree
open scoped Classical

variable {s : ℕ} {I J K : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [CommRing K] [IsDomain K] (F : System K s I) (G : System K s J)

variable (w : Part s → I → ℕ) (d : ℕ)

open MvPolynomial Finset
attribute [local instance] ChainWeight.partType ChainWeight.cellType

theorem top_closed (v : F.diagram.Vec (s+1)) :
    F.diagram.boundary (s+1) v = 0 :=
  F.above_top (s+1) (by omega) _

theorem high_bound :
    ∃ N : ℕ, ∀ m : Fin s →₀ ℕ, N < m.degree → ∀ a : K, ∀ v : F.diagram.Vec (s+1),
      monomial m a • v ∈ LinearMap.range (F.diagram.boundary s) := by
  choose r hr using F.nilpotent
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

theorem finite_polynomial :
    ∃ N : ℕ, ∀ d, N < d → ∀ x : Term w d K (s+1),
      F.push w d (s+1) x ∈ LinearMap.range (F.diagram.boundary s) := by
  obtain ⟨N,hN⟩ := F.high_bound
  let M := Finset.univ.sup (fun p => Finset.univ.sup (w p))
  refine ⟨M+N,?_⟩
  intro d hd x
  let v := F.push w d (s+1) x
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
  have hle : a ≤ M :=
    (Finset.le_sup (f := w (e.1.val.headD ⊤)) (mem_univ (show I from e.2))).trans
      (Finset.le_sup (f := fun p => Finset.univ.sup (w p)) (mem_univ _))
  have hf : slice a d (v e) = v e :=
    fixed (a := a) (n := d) (fun m => x ⟨e.1,e.2,m⟩)
  rw [← hf,slice,ite_eq_left (show a ≤ d by omega),homogeneousComponent_apply,
    Finset.sum_smul]
  apply Submodule.sum_mem
  intro m hm
  have he : m.degree = d-a := (mem_filter.mp hm).2
  exact hN m (by omega) _ _

theorem finite_support (h : F.Graded w) :
    ∃ N : ℕ, ∀ d, N < d → Subsingleton (F.Top w d) := by
  obtain ⟨N,hN⟩ := F.finite_polynomial w
  refine ⟨N,?_⟩
  intro d hd
  have zero (z : F.Top w d) : z = 0 := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u,hu⟩ := hN d hd x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨F.pull w d s u,by rw [← F.descends w d h,hu,F.recover]⟩
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

end Restrictions.System

end Cumulants

end
end CommutingLifts
