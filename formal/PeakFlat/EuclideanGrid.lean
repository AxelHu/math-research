import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! Actual half-open meshes in orthonormal coordinates. The occupied
cells of an essentially bounded probability measure yield a finite,
measurable, pairwise disjoint, a.e. covering grid. -/
noncomputable section
namespace PeakFlat.EuclideanGrid
open MeasureTheory Measure Set Metric Real Filter Topology Finset
open scoped RealInnerProductSpace ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

abbrev Ind (V : Type*) [AddCommGroup V] [Module ℝ V] := Fin (Module.finrank ℝ V)
abbrev Addr (V : Type*) [AddCommGroup V] [Module ℝ V] := Ind V → ℤ

def chart : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Ind V) := (stdOrthonormalBasis ℝ V).repr
def coord (x : V) : Ind V→ℝ := (chart x).ofLp
def corner (r : ℝ) (z : Addr V) : V :=
  chart.symm (WithLp.toLp 2 (fun i => r*(z i:ℝ)))
def box (r : ℝ) (z : Addr V) : Set (Ind V→ℝ) :=
  pi univ (fun i=>Ico (r*(z i:ℝ)) (r*((z i:ℝ)+1)))
def mesh (r : ℝ) (z : Addr V) : Set V := coord ⁻¹' box r z
def idx (r : ℝ) (x : V) : Addr V := fun i=>⌊coord x i/r⌋
def distConstant (V : Type*) [AddCommGroup V] [Module ℝ V] : ℝ :=
  √(Module.finrank ℝ V : ℝ)+1

theorem coord_measurePreserving : MeasurePreserving (coord : V→_) :=
  (PiLp.volume_preserving_ofLp (Ind V)).comp (chart (V:=V)).measurePreserving

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem box_measurable (r : ℝ) (z : Addr V) : MeasurableSet (box r z) :=
  MeasurableSet.pi (to_countable _) (fun _ _=>measurableSet_Ico)

theorem mesh_measurable (r : ℝ) (z : Addr V) : MeasurableSet (mesh r z) :=
  (box_measurable r z).preimage coord_measurePreserving.measurable

theorem mesh_volume {r : ℝ} (hr : 0<r) (z : Addr V) :
    volume.real (mesh r z)=r^Module.finrank ℝ V := by
  change (volume (coord ⁻¹' box r z)).toReal=_
  rw [coord_measurePreserving.measure_preimage (box_measurable r z).nullMeasurableSet]
  unfold box
  rw [Real.volume_pi_Ico_toReal (fun i=>mul_le_mul_of_nonneg_left (by linarith) hr.le)]
  simp only [show ∀ k : ℤ, r*((k:ℝ)+1)-r*(k:ℝ)=r from fun k=>by ring,
    Finset.prod_const,card_univ,Fintype.card_fin]

omit [MeasurableSpace V] [BorelSpace V] in
theorem mesh_contains_idx {r : ℝ} (hr : 0<r) (x : V) : x∈mesh r (idx r x) := by
  change coord x ∈ pi univ (fun i => Ico (r*(idx r x i:ℝ)) (r*((idx r x i:ℝ)+1)))
  rw [mem_univ_pi]
  intro i
  change r*((⌊coord x i/r⌋:ℤ):ℝ)≤coord x i ∧ coord x i<r*(((⌊coord x i/r⌋:ℤ):ℝ)+1)
  exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hr).mp (Int.floor_le _),
    by rw [mul_comm]; exact (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem idx_eq_of_mesh {r : ℝ} (hr : 0<r) {z : Addr V} {x : V} (hx : x∈mesh r z) :
    idx r x=z := by
  funext i
  change coord x ∈ pi univ (fun i => Ico (r*(z i:ℝ)) (r*((z i:ℝ)+1))) at hx
  have h := mem_univ_pi.mp hx i
  change ⌊coord x i/r⌋=z i
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h.1),
    (div_lt_iff₀ hr).mpr (by simpa only [mul_comm] using h.2)⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem mesh_disjoint {r : ℝ} (hr : 0<r) :
    Set.Pairwise (univ : Set (Addr V)) (fun i j=>Disjoint (mesh r i) (mesh r j)) :=
  fun _ _ _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
    hij ((idx_eq_of_mesh hr hi).symm.trans (idx_eq_of_mesh hr hj))

omit [MeasurableSpace V] [BorelSpace V] in
theorem coord_abs_le_norm (x : V) (i : Ind V) : |coord x i|≤‖x‖ := by
  rw [←Real.norm_eq_abs,←chart.norm_map x]
  exact PiLp.norm_apply_le _ i

theorem distConstant_pos (V : Type*) [AddCommGroup V] [Module ℝ V] :
    0<distConstant V := by unfold distConstant; positivity

omit [MeasurableSpace V] [BorelSpace V] in
theorem mesh_distance {r : ℝ} (hr : 0<r) (z : Addr V) (x : V) (hx : x∈mesh r z) :
    dist (corner r z) x≤distConstant V*r := by
  change coord x ∈ pi univ (fun i=>Ico (r*(z i:ℝ)) (r*((z i:ℝ)+1))) at hx
  rw [←chart.dist_map (corner r z) x,EuclideanSpace.dist_eq]
  have H (i : Ind V) : dist ((chart (corner r z)) i) ((chart x) i) ≤ r := by
    rw [corner,LinearIsometryEquiv.apply_symm_apply,Real.dist_eq]
    change |r*(z i:ℝ)-coord x i|≤r
    have e := mem_univ_pi.mp hx i
    exact abs_le.mpr ⟨by linarith only [e.2,show r*((z i:ℝ)+1)=r*(z i:ℝ)+r by ring],
      by linarith only [e.1,hr]⟩
  calc
    _ ≤ √(∑ _ : Ind V,r^2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _=>
      pow_le_pow_left₀ dist_nonneg (H i) _)
    _ = √(Module.finrank ℝ V:ℝ)*r := by
      rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hr.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold distConstant; linarith) hr.le

#print axioms mesh_volume
#print axioms mesh_contains_idx
#print axioms mesh_distance
def candidates (R r : ℝ) : Finset (Addr V) :=
  (Set.Finite.pi' (t:=fun _ : Ind V=>Icc ⌊-R/r⌋ ⌊R/r⌋) (fun _=>finite_Icc _ _)).toFinset

def occupied (ν : Measure V) (R r : ℝ) : Finset (Addr V) :=
  (candidates (V:=V) R r).filter (fun z=>0<ν (mesh r z))

omit [MeasurableSpace V] [BorelSpace V] in
theorem idx_mem_candidates (x : V) {R r : ℝ} (hr : 0<r) (hx : ‖x‖≤R) :
    idx r x∈candidates R r := by
  rw [candidates,Set.Finite.mem_toFinset]
  change ∀ i : Ind V,idx r x i∈Set.Icc ⌊-R/r⌋ ⌊R/r⌋
  intro i
  have H := (coord_abs_le_norm x i).trans hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp H
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right h₁ hr.le),
    Int.floor_mono (div_le_div_of_nonneg_right h₂ hr.le)⟩

omit [BorelSpace V] in
theorem occupied_positive (ν : Measure V) [IsFiniteMeasure ν] {R r : ℝ}
    {z : Addr V} (hz : z∈occupied ν R r) : 0<ν.real (mesh r z) :=
  ENNReal.toReal_pos (ne_of_gt (Finset.mem_filter.mp hz).2) (measure_ne_top _ _)

omit [BorelSpace V] in
theorem occupied_complete (ν : Measure V) {R r : ℝ} (hr : 0<r)
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (z : Addr V) :
    z∈occupied ν R r ↔ 0<ν (mesh r z) := by
  constructor
  · exact fun hz=>(Finset.mem_filter.mp hz).2
  · intro hz
    refine Finset.mem_filter.mpr ⟨?_,hz⟩
    by_contra hMissing
    have H : (mesh r z) ≤ᵐ[ν] (∅ : Set V) := hBound.mono fun x hx hxM=>by
      have e := idx_eq_of_mesh hr hxM
      exact False.elim (hMissing (e ▸ idx_mem_candidates x hr hx))
    exact (ne_of_gt hz) (le_antisymm ((measure_mono_ae H).trans_eq measure_empty) bot_le)

omit [BorelSpace V] in
theorem occupied_cover (ν : Measure V) {R r : ℝ} (hr : 0<r)
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    ∀ᵐ x ∂ν,∃ z∈occupied ν R r,x∈mesh r z := by
  have hEx : ∀ᵐ x ∂ν,∀ z∈candidates (V:=V) R r,ν (mesh r z)=0 → x∉mesh r z := by
    rw [eventually_all_finset]
    intro z _
    by_cases hz : ν (mesh r z)=0
    · have hAvoid : ∀ᵐ x ∂ν, x∉mesh r z := by rw [ae_iff]; simpa only [not_not] using hz
      exact hAvoid.mono (fun x hx _=>hx)
    · exact Eventually.of_forall (fun _ e=>False.elim (hz e))
  filter_upwards [hBound,hEx] with x hx hEx
  have hc := idx_mem_candidates x hr hx
  have hm := mesh_contains_idx hr x
  have hp : 0<ν (mesh r (idx r x)) := by
    by_contra! h
    exact hEx (idx r x) hc (le_antisymm h bot_le) hm
  exact ⟨idx r x,Finset.mem_filter.mpr ⟨hc,hp⟩,hm⟩

omit [BorelSpace V] in
theorem occupied_cell_local (ν : Measure V) {R r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) {z : Addr V} (hz : z∈occupied ν R r) :
    mesh r z⊆closedBall (0:V) (R+2*distConstant V) := by
  have hPos := (Finset.mem_filter.mp hz).2
  have hSome : ∃ x∈mesh r z,‖x‖≤R := by
    by_contra! hNone
    have H : (mesh r z) ≤ᵐ[ν] (∅ : Set V) := hBound.mono fun x hx hxM=>
      False.elim ((hNone x hxM).not_ge hx)
    exact (ne_of_gt hPos) (le_antisymm ((measure_mono_ae H).trans_eq measure_empty) bot_le)
  obtain ⟨y,hy,hYr⟩ := hSome
  intro x hx
  have hxc := mesh_distance hr z x hx
  have hyc := mesh_distance hr z y hy
  have hDist := dist_triangle x (corner r z) y
  rw [dist_comm x (corner r z)] at hDist
  have hNorm := dist_triangle x y (0:V)
  rw [dist_zero_right,dist_zero_right] at hNorm
  have hBound' := mul_le_mul_of_nonneg_left hr₁ (distConstant_pos V).le
  apply mem_closedBall_zero_iff.mpr
  linarith only [hxc,hyc,hDist,hNorm,hBound',hYr]

#print axioms occupied_complete
#print axioms occupied_cover
#print axioms occupied_cell_local

end PeakFlat.EuclideanGrid
