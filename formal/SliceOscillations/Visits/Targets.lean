import SliceOscillations.Visits.LocalControl

/-! For any tuple of directions a single rotation can bring all of them
into open sets forcing small counts while a reference direction enters
a prescribed arc. Arbitrary coincidences between the directions are allowed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.Targets

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open LocalControl

variable {d : ℕ}

theorem dense (t : Fin d → Circle) :
    ∀ᶠ w in residual Circle, ∀ j, t j * w ∈ GPSharpness.dark := by
  have z : ∀ᶠ w in residual Circle, ∀ j ∈ (Finset.univ : Finset (Fin d)),
      t j * w ∈ GPSharpness.dark := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    let g := Homeomorph.mulLeft (t j)
    exact (tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually
      (residual_of_dense_Gδ GPSharpness.residual.2 GPSharpness.residual.1)
  filter_upwards [z] with w a j
  exact a j (Finset.mem_univ j)

theorem hit (x u : Circle) (t : Fin d → Circle) {ε : ℝ} (p : 0 < ε) :
    ∃ (k : ℕ) (U : Fin d → Set Circle), dist (x * spin k) u < ε ∧
      (∀ j, IsOpen (U j)) ∧ (∀ j, t j * spin k ∈ U j) ∧ ∀ j, Safe ε (U j) := by
  obtain ⟨y,q⟩ := mul_left_surjective x u
  change x*y = u at q
  obtain ⟨w,a,r⟩ := (dense_of_mem_residual (dense t)).exists_mem_open
    (isOpen_ball.preimage (continuous_const.mul continuous_id))
    ⟨y,show x*y ∈ ball u ε by rw [q]; exact mem_ball_self p⟩
  choose U o m b using fun j => dark (a j) p
  let V := (fun z : Circle => x*z) ⁻¹' ball u ε ∩
    ⋂ j, (fun z : Circle => t j*z) ⁻¹' U j
  have op : IsOpen V := (isOpen_ball.preimage (continuous_const.mul continuous_id)).inter
    (isOpen_iInter_of_finite fun j => (o j).preimage (continuous_const.mul continuous_id))
  have ne : V.Nonempty := ⟨w,r,mem_iInter.mpr m⟩
  have orbit : DenseRange spin := tiny.rotation_dense tiny_residue
  obtain ⟨_,⟨k,rfl⟩,f,g⟩ := Dense.exists_mem_open orbit op ne
  exact ⟨k,U,f,o,mem_iInter.mp g,b⟩

abbrev Parameters (d : ℕ) := Circle × Circle × (Fin d → Circle)

def window (ε : ℝ) (U : Fin d → Set Circle) (k : ℕ) : Set (Parameters d) :=
  {t | dist (t.1 * spin k) t.2.1 < ε} ∩
    ⋂ j, {t | t.2.2 j * spin k ∈ U j}

theorem opened {U : Fin d → Set Circle} (o : ∀ j, IsOpen (U j)) (k : ℕ) (ε : ℝ) :
    IsOpen (window ε U k) := by
  refine IsOpen.inter (isOpen_lt ?_ continuous_const) (isOpen_iInter_of_finite fun j => ?_)
  · exact (continuous_fst.mul continuous_const).dist (continuous_fst.comp continuous_snd)
  exact (o j).preimage
    (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).mul continuous_const)

end SliceOscillations.Visits.Targets
