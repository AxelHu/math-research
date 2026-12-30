module

public import PriceRecordSingle.Reverse
public import PriceRecordUnitary.Projective

/-! Global phase freedom at arbitrary positive arity. Putting the
inverse scalar on just one record absorbs the common output phase. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordArity PhasePrices.RecordUnitary Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}

def Projective (r : (R → A) → J → C) (s : (R → B) → J → D)
    (f : (R → A) → UnitAddCircle) (g : (R → B) → UnitAddCircle) : Prop :=
  ∃ (U : R → Gate A B) (M : J → Gate C D) (c : ℂ), ‖c‖ = 1 ∧
    (tensor U).M * (array r f * (tensor M).Mᵀ) = c • array s g

theorem rephase_tensor (U : R → Gate A B) (i : R) {c : ℂ} (hc : ‖c‖ = 1) :
    (tensor (Function.update U i ((U i).rephase c hc))).M = star c • (tensor U).M := by
  apply Matrix.ext
  intro z x
  simp only [tensor,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (U j).M (z j) (x j))
    (mem_univ i),Function.update_self,
    show ((U i).rephase c hc).M (z i) (x i) = star c * (U i).M (z i) (x i) from rfl,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem projective_iff [Nonempty R] :
    Projective r s f g ↔ Comparison r s f g := by
  obtain ⟨i⟩ := ‹Nonempty R›
  constructor
  · rintro ⟨U,M,c,hc,h⟩
    refine ⟨Function.update U i ((U i).rephase c hc),M,array_iff.mpr ?_⟩
    rw [rephase_tensor,Matrix.smul_mul,h,smul_smul,complex_unit hc,one_smul]
  rintro ⟨U,M,h⟩
  exact ⟨U,M,1,norm_one,by rw [one_smul,array_iff.mp h]⟩

theorem projective_iff_witnesses [Nonempty R] [Nonempty A]
    (hs : Function.Injective s) (hd : Erasure s) :
    Projective r s f g ↔ ∃ (u : R → A ≃ B) (e : J → C ≃ D), Witnesses r s f g u e :=
  projective_iff.trans (comparison_iff hs hd)

end PhasePrices.RecordSingle
