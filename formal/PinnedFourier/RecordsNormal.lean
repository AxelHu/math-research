import PinnedFourier.RecordsMatrix

/-! A unit normal to any set of at most three records and its stability
under sup-norm rounding. Vectors are written in Euclidean coordinates. -/

open Finset Matrix
noncomputable section
namespace PinnedFourier.Records

abbrev Vec := Four → ℝ

def IsUnitVec (x : Vec) : Prop := dotProduct x x = 1

theorem self_entry (x : Vec) (i : Four) : x i ^ 2 ≤ dotProduct x x := by
  rw [sq]
  exact single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (mem_univ i)

theorem IsUnitVec.bound {x : Vec} (hx : IsUnitVec x) (i : Four) : |x i| ≤ 1 := by
  have h := self_entry x i
  rw [show dotProduct x x = 1 from hx] at h
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by simpa using h)

theorem self_pos {x : Vec} (hx : x ≠ 0) : 0 < dotProduct x x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (sq_pos_of_ne_zero hi).trans_le (self_entry x i)

theorem normalized {x : Vec} (hx : x ≠ 0) :
    IsUnitVec ((Real.sqrt (dotProduct x x))⁻¹ • x) := by
  have hp := self_pos hx
  have hs := Real.sq_sqrt hp.le
  have hn := Real.sqrt_pos_of_pos hp
  unfold IsUnitVec
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  exact hs.symm

variable {V : Type*}

theorem normal_exists (vec : V → Vec) {S : Finset V} (hs : S.card ≤ 3) :
    ∃ e : Vec, IsUnitVec e ∧ ∀ v ∈ S, dotProduct (vec v) e = 0 := by
  let A : Matrix S Four ℝ := Matrix.of fun (s : S) => vec s
  have hni : ¬ Function.Injective A.mulVecLin := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at h
    omega
  obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hni
  have hn : x-y ≠ 0 := sub_ne_zero.mpr hne
  have hz : A.mulVecLin (x-y) = 0 := by rw [map_sub,he,sub_self]
  refine ⟨_,normalized hn,?_⟩
  intro v hv
  have hh : dotProduct (vec v) (x-y) = 0 := congrFun hz ⟨v,hv⟩
  rw [dotProduct_smul,hh,smul_zero]

theorem dot_round {v e e' : Vec} {δ : ℝ} (hv : IsUnitVec v)
    (he : ∀ i, |e' i - e i| ≤ δ) :
    |dotProduct v e'| ≤ |dotProduct v e| + 4 * δ := by
  have hd : |dotProduct v (e' - e)| ≤ 4 * δ := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Four, δ := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul,Pi.sub_apply]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hv.bound i)).trans (he i)
      _ = _ := by norm_num [Four]
  calc
    _ = |dotProduct v e + dotProduct v (e' - e)| := by rw [← dotProduct_add,add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hd)

end PinnedFourier.Records
