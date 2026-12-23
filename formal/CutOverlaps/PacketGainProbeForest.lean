import CutOverlaps.PacketGainProbeTree
import CutOverlaps.ShortLists

/-! Per-cell geometry and the total information price. A set of
exceptional cells may be discarded at log-cardinality cost.
Only the local number of labels is charged. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}

open CutOverlaps.Components

variable {I M : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace M]
    {code : Ω → I} {x : I → M} {R : Set Ω}


theorem Small.nonneg (s : Small β δ ε) : 0 ≤ ε :=
  (overhead_nonneg s.pos.le (by linarith only [s.tiny])).trans s.rate

theorem log_nonneg (I : Type*) [Fintype I] [Nonempty I] :
    0 ≤ bits (1/(Fintype.card I:ℝ)) := by
  have big : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact bits_nonneg (by positivity) ((div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using big))

def Determines (F V : Cells Ω) (code : Ω → I) : Prop :=
  ∀ z y, y ∈ F.atPoint z → code y = code z → y ∈ V.atPoint z

omit [Nonempty I] in
theorem Determines.lists (h : Determines F V code) : Lists V F (Fintype.card I) := by
  classical
  intro z
  let f (i : I) : Set Ω := ⋃ y ∈ F.atPoint z, ⋃ (_ : code y = i), V.atPoint y
  refine ⟨Finset.univ.image f,Finset.card_image_le.trans (by simp),?_⟩
  intro y hy
  refine Finset.mem_image.mpr ⟨code y,Finset.mem_univ _,?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨w,hw,p⟩ := mem_iUnion₂.mp hu
    obtain ⟨eq,val⟩ := mem_iUnion.mp p
    have same : w ∈ F.atPoint y := by rw [F.stable hy]; exact hw
    rw [V.stable (h y w same eq)] at val
    exact val
  · intro hu
    exact mem_iUnion₂.mpr ⟨y,hy,mem_iUnion.mpr ⟨rfl,hu⟩⟩

private theorem local_price (label : Determines F V code) (cell : D ∈ F.parts) :
    entropy μ D V (blank Ω) ≤ μ.real D * bits (1/(Fintype.card I:ℝ)) := by
  have md := F.part_meas cell
  have eq : entropy μ D V (blank Ω) = entropy μ D V F := by
    unfold entropy
    refine setIntegral_congr_fun md (fun y hy => ?_)
    simp only [score,pointCost,pair,blank_at,univ_inter,inter_univ,F.eq_of_mem cell hy,
      ←inter_assoc,inter_self]
  exact eq.le.trans (label.lists.price μ Fintype.card_pos md)

def Charts (μ : Measure Ω) (P V O F : Cells Ω) (E : Set Ω) (code : Ω → I)
    (M : Type*) [PseudoMetricSpace M] (β δ : ℝ) : Prop :=
  ∀ D ∈ F.parts, D ⊆ E ∨ ∃ x : I → M, Nonempty (Layout μ P V O D code x β δ)

theorem Charts.bound (charts : Charts μ P V O F E code M β δ)
    (s : Small β δ ε) (known : P.refines F) (label : Determines F V code)
    (mE : MeasurableSet E) :
    (1-ε) * entropy μ univ V F ≤ cmi μ P O F +
      (Fintype.card I:ℝ) * overhead δ * μ.real univ +
        μ.real E * bits (1/(Fintype.card I:ℝ)) := by
  rw [cmi_symm,cmi,entropy_base μ V F,entropy_base μ O F,entropy_rows μ O F P,
    ← F.mass_sum μ MeasurableSet.univ,← F.mass_sum μ mE,
    Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun D cell => ?_
  have md := F.part_meas cell
  rw [univ_inter]
  rcases charts D cell with bad|⟨x,⟨l⟩⟩
  · rw [inter_eq_right.mpr bad]
    have prior := entropy_nonneg μ md V (blank Ω)
    have info := sub_nonneg.mpr (entropy_mono μ md O
      (show P.refines (blank Ω) from fun y => by rw [blank_at]; exact subset_univ _))
    have nn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
      s.charge) (show 0 ≤ μ.real D from measureReal_nonneg)
    linarith only [info,nn,local_price (μ := μ) label cell,mul_nonneg s.nonneg prior]
  have st : Stable P D := by
    intro y hy
    rw [←F.eq_of_mem cell hy]
    exact known y
  exact (l.bound s md st).trans (le_add_of_nonneg_right
    (mul_nonneg measureReal_nonneg (log_nonneg I)))

end DistinctPressure.PacketGain.Probe
