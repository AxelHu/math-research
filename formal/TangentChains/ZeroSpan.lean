import TangentChains.ColumnRank
import TangentChains.ActiveForms
import TangentChains.Domination

/-! A common contact obtained by summing spanning tests. Its active
forms are precisely the given forms vanishing on the entire zero set. -/

noncomputable section
namespace TangentChains.Reduction

open ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ} {h : E →ₗ[ℝ] ℝ}

def zeros (K : Set E) (R : E → ℝ) := {p | p ∈ K ∧ R p = 0}

def positive (K : Set E) (h : E →ₗ[ℝ] ℝ) := {p | p ∈ K ∧ 0 < h p}

def live [Fintype ι] (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ) :=
  Finset.univ.filter (fun i => ∀ x ∈ zeros K R, F i x = 0)

theorem sum_mem (hc : ConeHyp K) (U : Finset E) (hU : ∀ x ∈ U, x ∈ K) :
    ∑ x ∈ U, x ∈ K := by
  induction U using Finset.induction_on with
  | empty => simpa using hc.zero
  | @insert x U hx ih =>
    rw [Finset.sum_insert hx]
    exact hc.add (hU _ (Finset.mem_insert_self _ _))
      (ih fun y hy => hU y (Finset.mem_insert_of_mem hy))

theorem positive_operations (hc : ConeHyp K) (h : E →ₗ[ℝ] ℝ) :
    PositiveOperations (positive K h) := by
  constructor
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩ t ht
    refine ⟨hc.add hx (hc.scale ht hy),?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg hx' (mul_nonneg ht hy'.le)
  rintro x ⟨hx,hx'⟩ t ht
  exact ⟨hc.scale ht.le hx,by rw [map_smul,smul_eq_mul]; exact mul_pos ht hx'⟩

theorem positive_point (hu : UnboundedRatio K R h) : ∃ p ∈ K, 0 < h p := by
  obtain ⟨p,hp,hh⟩ := hu 0 le_rfl
  exact ⟨p,hp,by simpa using hh⟩

theorem cover_nonnegative [Finite ι] (hc : ConeHyp K) (hh : h ∈ DualPos K)
    (hp : ∃ p ∈ K, 0 < h p) (hy : PositiveCover K F h) (hm : MaximumOn K F R) :
    ∀ x ∈ K, 0 ≤ R x := by
  intro x hx
  by_contra! hn
  have hf (i : ι) := ((hm x hx).1 i).trans_lt hn
  have he := hy.vanish hh hx (fun i => (hf i).le)
  obtain ⟨p,hp,hz⟩ := hp
  obtain ⟨i,hi⟩ := hy.to_active hc hx (fun i => (hf i).le) he p hp hz
  rw [active,if_neg (hf i).ne,LinearMap.zero_apply] at hi
  exact hi.false

variable [FiniteDimensional ℝ E]

theorem spanning_contact (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ p ∈ zeros K R, ∀ i, F i p = 0 → ∀ x ∈ zeros K R, F i x = 0 := by
  obtain ⟨U,hU,hs⟩ := spanning_tests (zeros K R)
  let p := ∑ x ∈ U, x
  have hp : p ∈ K := sum_mem hc U fun x hx => (hU hx).1
  have hn (i : ι) (x : E) (hx : x ∈ U) : F i x ≤ 0 :=
    ((hm x (hU hx).1).1 i).trans_eq (hU hx).2
  obtain ⟨j,hj⟩ := (hm _ hp).2
  have hz : R p = 0 := by
    refine le_antisymm ?_ (hr p hp)
    rw [← hj]
    unfold p
    rw [map_sum]
    exact Finset.sum_nonpos (hn j)
  refine ⟨p,⟨hp,hz⟩,?_⟩
  intro i hi
  unfold p at hi
  rw [map_sum] at hi
  exact hs _ ((Finset.sum_eq_zero_iff_of_nonpos (hn i)).mp hi)

theorem live_cover [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R) :
    ∀ x ∈ positive K h, ∃ i ∈ live K F R, 0 < F i x := by
  obtain ⟨p,⟨hp,hz⟩,ha⟩ := spanning_contact hc hm hr
  have hu (i : ι) := ((hm _ hp).1 i).trans_eq hz
  have hy := (hm.cover hr hh).to_active hc hp hu ((hh _ hp).2 hz)
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi⟩ := hy _ hx hx'
  by_cases he : F i p = 0
  · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha i he⟩,by simpa [active,he] using hi⟩
  rw [active,if_neg he,LinearMap.zero_apply] at hi
  exact hi.false.elim

theorem zero_dimension (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hu : UnboundedRatio K R h) :
    0 < Module.finrank ℝ (Submodule.span ℝ (zeros K R)) := by
  have hz : ∃ x ∈ zeros K R, x ≠ 0 := by
    by_contra! hn
    have hy (x) (hx : x ∈ K) (hx' : x ≠ 0) : ∃ i, 0 < F i x := by
      obtain ⟨i,hi⟩ := (hm x hx).2
      exact ⟨i,hi.symm ▸ lt_of_le_of_ne (hr x hx) fun he => hx' (hn x ⟨hx,he.symm⟩)⟩
    obtain ⟨c,hc',hb⟩ := (hc.margin_without_zero hy h).dominates hm hr
    obtain ⟨x,hx,hx'⟩ := hu _ hc'
    exact hx'.not_ge (hb x hx)
  obtain ⟨x,hx,hne⟩ := hz
  letI : Nontrivial (Submodule.span ℝ (zeros K R)) :=
    ⟨⟨⟨x,Submodule.subset_span hx⟩,0,fun he => hne (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos

end TangentChains.Reduction
