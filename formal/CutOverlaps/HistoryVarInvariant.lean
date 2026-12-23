import CutOverlaps.HistoryVarFactor

/-! A Bernoulli system preserving a nonempty compact set is enough
for the measure theorem. Even the normalized coding from zero lands
on that set, by convergence from an arbitrary point of the set. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary Components

namespace Law

theorem chi_pos (p : Law A) (real : q.real) : 0 < p.chi q.factor := by
  let f := fun i => bits |q.factor i|
  obtain ⟨j,_,least⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  have pos : 0 < f j := by
    rw [show f j = _ from congrArg bits (q.norm_factor real j)]
    exact div_pos (neg_pos.mpr (Real.log_neg (q.positive _) (q.contract _))) log_two_pos
  have h : MeasurePreserving (fun w : Path A => w 0) p.μ (p.μ.map fun w => w 0) :=
    ⟨measurable_pi_apply _,rfl⟩
  have it := h.integrable_comp_of_integrable (Integrable.of_finite (f := f))
  have bound := integral_mono (μ := p.μ) (integrable_const (f j)) it
    (fun x => least (x 0) (Finset.mem_univ _))
  rw [integral_const,probReal_univ,one_smul] at bound
  exact pos.trans_le bound

theorem score_source (p : Process A) (real : q.real) (V : Submodule ℝ ℂ) :
    (Law.source p).score q.factor q.b V = q.cost p (Frame.plane V) := by
  have clock : (Law.source p).chi q.factor = Natural.chi p q.marker := by
    unfold chi
    simp only [q.norm_factor real]
    rfl
  rw [score,rate_source,clock,Frame.cost,Frame.plane,LinearEquiv.finrank_map_eq]
  exact congrArg (fun r => (finrank ℝ V:ℝ) + r / Natural.chi p q.marker)
    (q.induced_rate real V p)

end Law

structure Region (q : Frame A) (K : Set ℂ) : Prop where
  compact : IsCompact K
  live : K.Nonempty
  maps : ∀ i, MapsTo (q.map i) K K

variable {K : Set ℂ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Region.support (c : Region q K) (w : Path A) :
    Natural.code q.clock q.bounded w ∈ embed '' K := by
  obtain ⟨z,hz⟩ := c.live
  have stay (n : ℕ) : MapsTo (composeMaps q.map n w) K K := by
    induction n with
    | zero => exact mapsTo_id _
    | succ n ih => exact ih.comp (c.maps (w n))
  exact (c.compact.image embed.continuous).isClosed.mem_of_tendsto (q.starts w z)
    (Eventually.of_forall fun n => mem_image_of_mem _ (stay n hz))

theorem Region.upper (c : Region q K) (real : q.real) (p : Process A) (hp : p.Positive) :
    ∃ V, ENNReal.ofReal ((Law.source p).score q.factor q.b V) ≤ dimH K := by
  obtain ⟨D,dim,nn,_,_,W,value⟩ := q.real_dimension real p hp
  have H := Curve.hausdorff_of_exact (q.image p) nn dim
  have pos : q.image p (embed '' K) ≠ 0 := by
    have full : (Natural.code q.clock q.bounded) ⁻¹' (embed '' K) = univ :=
      eq_univ_of_forall c.support
    rw [Frame.image,Natural.image,Measure.map_apply (Natural.measurable _ _)
      (c.compact.image embed.continuous).measurableSet,full,measure_univ]
    exact one_ne_zero
  obtain ⟨V,rfl⟩ := Frame.plane_surjective W
  refine ⟨V,?_⟩
  rw [Law.score_source p real,←value,←embed.isometry.dimH_image K]
  exact H.positive _ pos

end CutOverlaps.History.Sets.Variation
