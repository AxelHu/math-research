import ExposureLength.SmallTest

/-! To transfer an unbounded ratio to the initial supporting form,
move the witnesses by the original value times a fixed unit point.
This also handles the case in which the initial form was zero. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable {v : E}

def weights (F : ι → E →ₗ[ℝ] ℝ) (v : E) (i : ι) := 1 + |F i v|

theorem move_ratio (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ z ∈ K, 0 ≤ R z) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h)
    (hg : g ∈ DualFace K R) (hle : ∀ z ∈ K, g z ≤ R z)
    (hv : v ∈ K) (h1 : g v = 1) (s : Finset ι) :
    ratio (sliced K F g s (weights F v)) g h := by
  intro c hc'
  obtain ⟨k,hk,hu'⟩ := hu (2*c) (by positivity)
  have hp : 0 < h k := (mul_nonneg (by positivity) (hr _ hk)).trans_lt hu'
  have ht : 0 < R k := lt_of_le_of_ne (hr _ hk) (fun he => hp.ne' ((hh k hk).2 he.symm))
  let z := k + R k • v
  have hz : z ∈ K := hc.add hk (hc.scale ht.le hv)
  have he : g z = g k + R k := by
    unfold z
    rw [map_add,map_smul,h1,smul_eq_mul,mul_one]
  have hb : R k ≤ g z := by rw [he]; exact le_add_of_nonneg_left (hg k hk).1
  have hx : z ∈ sliced K F g s (weights F v) := by
    refine ⟨hz,fun i => ?_⟩
    change F i z - weights F v i • g z ≤ 0
    rw [sub_nonpos,smul_eq_mul]
    have hw : 0 ≤ weights F v i := add_nonneg zero_le_one (abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hw)
    unfold z weights
    rw [map_add,map_smul,smul_eq_mul,add_mul,one_mul,mul_comm (R k)]
    exact add_le_add ((hm k hk).1 i) (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le)
  refine ⟨z,hx,ht.trans_le hb,?_⟩
  have hl : g z ≤ 2 * R k := by rw [he,two_mul]; exact add_le_add_left (hle k hk) _
  have ht' : h k ≤ h z := by
    unfold z
    rw [map_add,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (hh v hv).1)
  have hy := mul_le_mul_of_nonneg_left hl hc'
  rw [← mul_assoc,mul_comm c 2] at hy
  exact hy.trans_lt (hu'.trans_le ht')

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem ratio_test_of_failure (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ z ∈ K, 0 ≤ R z) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ n, n < Fintype.card ι ∧
      n + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
      ∀ r ≥ n, SmallRatio K r := by
  obtain ⟨w,hw,hc'⟩ := face_gauge K R
  have hu' := transfer_ratio hh hu hc'
  obtain ⟨a,ha,hg,y,hy,h1⟩ := unit_support hc hm hr hw (positive_point hu')
  obtain ⟨s,_,hs,hb,he⟩ := original_face hc hm hr a ha hg
    ⟨y,hy,one_pos.trans_eq h1.symm⟩ hw hc' hu'
  let g := average F a
  let L (i : s) := F i - weights F y i • g
  refine ⟨s.card,hs,hb,fun r hle => ⟨g,fun z hz => (hg z hz).1,
    subcone K L,fun _ hz => hz.1,subcone_region hc L,subcone_closed hc L,
      small_subcone K L (by simpa only [Fintype.card_coe] using hle),h,?_,?_⟩⟩
  · exact (he (weights F y) r hle).2.ge hh
  exact move_ratio hc hm hr hh hu hg (fun _ hz => average_le ha hm hz) hy h1 s

end TangentChains.Difference
