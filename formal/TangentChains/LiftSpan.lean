import TangentChains.LiftImage
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The lift spans a space of dimension exactly n+2. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ}

def transverse (n : ℕ) : Vec n →ₗ[ℝ] Space n where
  toFun v := (0,0,v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem normal_lift (k : Fin n) {y : Vec n} (hy : y ∈ body n) (hne : y ≠ mark) :
    ∃ a : ℝ, 0 ≤ a ∧ (a,1,y) ∈ lifted k := by
  obtain ⟨b,hb,he,hd⟩ := positive_rows k hy hne
  refine ⟨(defect b)⁻¹,(inv_pos.mpr hd).le,b,hb,(inv_pos.mpr hd).le,zero_le_one,hd.le,
    (inv_mul_cancel₀ hd.ne').symm.le,?_⟩
  change y = (1:ℝ) • position b
  rw [one_smul,he]

theorem direction_span (k : Fin n) {y : Vec n} (hy : y ∈ body n) (hne : y ≠ mark) :
    (0,1,y) ∈ Submodule.span ℝ (lifted k) := by
  obtain ⟨a,ha,h⟩ := normal_lift k hy hne
  have he : ((0,1,y) : Space n) = ((a,1,y) : Space n) - (a,0,(0 : Vec n)) := by simp
  rw [he]
  exact Submodule.sub_mem _ (Submodule.subset_span h) (Submodule.subset_span (axis_mem k ha))

theorem center_good (k : Fin n) : (center : Vec n) ∈ body n ∧ (center : Vec n) ≠ mark := by
  constructor
  · simpa using round_in_body k (v := 0) (by simp [sq]) (by simp)
  intro he
  have hh := congrFun he ⟨0,Nat.zero_lt_of_lt k.isLt⟩
  norm_num [center,mark,orientation] at hh

theorem unit_span (k i : Fin n) : transverse n (Pi.single i 1) ∈ Submodule.span ℝ (lifted k) := by
  let v : Vec n := Pi.single i 1
  have hv : sq v ≤ 1 := by
    rw [sq,Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v,hj,Pi.single_eq_of_ne]
    · simp
  have hmem := round_in_body i hv fun j hj => Pi.single_eq_of_ne hj.ne' _
  have hne : center + v ≠ mark := by
    intro he
    let j : Fin n := ⟨0,Nat.zero_lt_of_lt k.isLt⟩
    have hh := congrFun he j
    by_cases hij : j = i
    · rw [Pi.add_apply,show v j = 1 by simp [v,hij]] at hh
      norm_num [center,mark,orientation,j] at hh
    rw [Pi.add_apply,show v j = 0 from Pi.single_eq_of_ne hij _] at hh
    norm_num [center,mark,orientation,j] at hh
  have he : transverse n v = (0,1,center + v) - (0,1,center) := by
    change ((0:ℝ),(0:ℝ),v) = _
    simp
  change transverse n v ∈ _
  rw [he]
  exact Submodule.sub_mem _ (direction_span k hmem hne)
    (direction_span k (center_good k).1 (center_good k).2)

theorem transverse_span (k : Fin n) (v : Vec n) :
    transverse n v ∈ Submodule.span ℝ (lifted k) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Vec n) := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  rw [hv,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (unit_span k i)

theorem full_span (k : Fin n) : Submodule.span ℝ (lifted k) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a,s,y⟩ _
  let V := Submodule.span ℝ (lifted k)
  have ha : (a,0,0) ∈ V := by
    have h := V.smul_mem a (Submodule.subset_span (axis_mem k zero_le_one))
    simpa using h
  have hs : (0,s,s • (center : Vec n)) ∈ V := by
    have h := V.smul_mem s (direction_span k (center_good k).1 (center_good k).2)
    simpa using h
  have hy : (0,0,y - s • center) ∈ V := transverse_span k _
  simpa using V.add_mem ha (V.add_mem hs hy)

theorem dimension (n : ℕ) : Module.finrank ℝ (Space n) = n + 2 := by
  unfold Space Vec
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,Module.finrank_self]
  omega

end TangentChains.Marked
