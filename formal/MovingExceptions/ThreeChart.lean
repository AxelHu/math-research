import MovingExceptions.TenVariables

/-! Three arbitrary quadratics in the eight base variables and
one varying linear combination of the two remaining variables. -/
noncomputable section
namespace MovingExceptions.ThreeRows
open Module Set MeasureTheory MovingExceptions.Quadratics
open scoped ENNReal

abbrev Chart := (Fin 3 → Sym2 A → ℝ) × (Fin 3 → A → ℝ) × (Fin 3 → ℝ) × ℝ

def encode (p : Chart) (i : Fin 3) : Term → ℝ
  | .inl b => p.1 i b
  | .inr (.inl (j,a)) => if j = 0 then p.2.1 i a else p.2.2.2 * p.2.1 i a
  | .inr (.inr j) =>
    ![p.2.2.1 i,2 * p.2.2.2 * p.2.2.1 i,p.2.2.2^2 * p.2.2.1 i] j

def decode (r : Rows) : Chart :=
  (fun i b => r i (.inl b),fun i a => r i (mixed 0 a),
   fun i => r i (endTerm 0), r 0 (mixed 1 none) / r 0 (mixed 0 none))

def good : Set Chart := {p | 0 < p.2.1 0 none}
def pivot : Set Rows := {r | 0 < r 0 (mixed 0 none)}

theorem recover {p : Chart} (hp : p ∈ good) : decode (encode p) = p := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change p.2.2.2 * p.2.1 0 none / p.2.1 0 none = p.2.2.2
  exact mul_div_cancel_right₀ _ (ne_of_gt hp)

theorem encode_smooth : ContDiff ℝ 1 encode := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  rcases j with b|⟨j,a⟩|j
  · simp only [encode]
    fun_prop
  · by_cases h : j = 0 <;> simp only [encode,h,if_true,if_false] <;> fun_prop
  · fin_cases j <;> simp [encode] <;> fun_prop

theorem decode_smooth : ContDiffOn ℝ 1 decode pivot := by
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_))
  · fun_prop
  · fun_prop
  · fun_prop
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ h => ne_of_gt h)

theorem parameters : finrank ℝ Chart = 166 := by
  simp [Chart,A,Sym2.card,finrank_pi_fintype,finrank_prod]
  decide

theorem chart_dimension : dimH (encode '' good) = 166 := by
  have hopen : IsOpen good := isOpen_lt continuous_const (by fun_prop)
  have hp : ((0,fun _ _ => 1,0,0) : Chart) ∈ good := zero_lt_one (α := ℝ)
  have hd : dimH good = 166 := by
    rw [Real.dimH_of_mem_nhds (hopen.mem_nhds hp),parameters]
    norm_num
  have hc : Convex ℝ pivot :=
    convex_halfSpace_gt (f := fun r : Rows => r 0 (mixed 0 none))
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
  have hi : encode '' good ⊆ pivot := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  have hh : decode '' (encode '' good) = good := by
    rw [image_image]
    exact Eq.trans (image_congr (fun _ hp => recover hp)) (image_id good)
  have hb := decode_smooth.dimH_image_le hc hi
  rw [hh,hd] at hb
  exact le_antisymm ((encode_smooth.contDiffOn.dimH_image_le convex_univ
    (subset_univ good)).trans_eq hd) hb

end MovingExceptions.ThreeRows
