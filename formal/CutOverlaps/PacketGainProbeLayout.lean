import CutOverlaps.PacketGainProbeSplit
import CutOverlaps.LayoutCut

/-! A metric layout chooses the band separately at each node.
Only outcomes in the given coarse cell are used when splitting.
Candidate masses can vanish. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}

open CutOverlaps.Components

variable {I M : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace M]
    {code : Ω → I} {x : I → M} {R : Set Ω}


structure Layout (μ : Measure Ω) (P V O : Cells Ω) (R : Set Ω)
    (code : Ω → I) (x : I → M) (β δ : ℝ) where
  known : Indexing P code
  lo : ℕ
  hi : ℕ
  order : lo ≤ hi
  narrow : spans x (code '' R) lo
  resolves : ∀ z ∈ R, ∀ y ∈ R, dist (x (code z)) (x (code y)) ≤ tolerance hi →
    y ∈ V.atPoint z
  probes : ∀ k, lo ≤ k → k < hi → AtBand μ P O R code x k (1-β) δ

omit [MeasurableSpace Ω] [Nonempty I] in
private theorem smaller {B : Set I} {z : Ω} (hz : z ∈ D) (absent : code z ∉ B) :
    (code '' (D ∩ code ⁻¹' B)).ncard < (code '' D).ncard := by
  refine Set.ncard_lt_ncard ⟨image_mono inter_subset_left,?_⟩
  intro h
  obtain ⟨y,hy,eq⟩ := h (mem_image_of_mem code hz)
  exact absent (eq ▸ (show code y ∈ B from hy.2))

theorem Layout.split (l : Layout μ P V O R code x β δ) (nn : 0 ≤ δ) (sub : D ⊆ R)
    (d : MeasurableSet D) (stable : Stable P D) (unresolved : ¬ Solved μ V D) :
    ∃ A, ∃ a : MeasurableSet A, P.refines (flag A a) ∧
      Nonempty (Test μ O β δ D A) ∧
      (code '' (D ∩ A)).ncard < (code '' D).ncard ∧
      (code '' (D ∩ Aᶜ)).ncard < (code '' D).ncard := by
  have wide : ¬ spans x (code '' D) l.hi := by
    intro close
    apply unresolved
    exact Filter.Eventually.of_forall fun z hz =>
      Filter.Eventually.of_forall fun y hy =>
        l.resolves z (sub hz) y (sub hy)
          (close _ (mem_image_of_mem code hz) _ (mem_image_of_mem code hy))
  have narrow : spans x (code '' D) l.lo :=
    fun _ hi _ hj => l.narrow _ (image_mono sub hi) _ (image_mono sub hj)
  obtain ⟨k,lo,hi,cover,miss⟩ := last_span l.order narrow wide
  obtain ⟨B,rare,⟨z,hz,mem⟩,apart⟩ := orient μ d l.known miss
  obtain ⟨E,mE,read,yes,no⟩ := ((l.probes k lo hi).mono sub).combine nn cover apart
  let A := code ⁻¹' B
  have mA := l.known.side B
  have rd := l.known.read B
  have nonempty : 0 < μ.real (D ∩ Aᶜ) := by
    unfold A
    linarith only [rare,cut_mass μ d mA,Grid.unresolved_mass unresolved]
  obtain ⟨y,hy⟩ := nonempty_of_positive nonempty
  refine ⟨A,mA,rd,?_,smaller hy.1 hy.2,?_⟩
  · have live : ∀ᵐ z ∂μ, z ∈ (univ : Set Ω) := Filter.Eventually.of_forall (fun _ => mem_univ _)
    have ok := (stable.left rd).aggregate (μ := μ) (u := 1-β) (v := 1)
      (d.inter mA) MeasurableSet.univ mE live
      (fun y hy _ => by rw [univ_inter,one_mul]; exact yes y hy.1 hy.2)
    have err := (stable.right rd).aggregate (μ := μ) (u := 1) (v := δ)
      (d.inter mA.compl) mE MeasurableSet.univ live
      (fun y hy _ => by rw [univ_inter,one_mul]; exact no y hy.1 hy.2)
    rw [one_mul,univ_inter,inter_left_comm,←inter_assoc] at ok err
    exact ⟨⟨E,mE,read,rare,ok,err⟩⟩
  · unfold A
    rw [←preimage_compl]
    exact smaller hz (show code z ∉ Bᶜ from fun h => h mem)

end DistinctPressure.PacketGain.Probe
