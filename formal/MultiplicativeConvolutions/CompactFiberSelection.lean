import MultiplicativeConvolutions.CompactFiberTree
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-! A Borel section of each compact incidence over its actual first projection.
The choices in countably many closed-ball tests deliver measurable approximants;
a compact nested intersection gives their fiberwise pointwise limit. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactFiberSelection
open Set Filter MeasureTheory Topology
open MultiplicativeConvolutions.CompactFiberTree
open scoped Classical
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MetricSpace Y]

theorem branch_point (L : Set (X×Y)) (hL : IsCompact L) (y : ℕ→Y) (hy : DenseRange y)
    (r : ℕ→ℝ) (hr : ∀ n,0<r n) (x : X) (hx : x∈Prod.fst '' L) :
    ∃ b,(x,b)∈L ∧ ∀ n,dist b (y (next L y r (path L y r n x) x))≤r n := by
  let t (n : ℕ) : Set (X×Y) := (L ∩ Prod.fst ⁻¹' {x}) ∩ Prod.snd ⁻¹' cell y r (path L y r n x)
  have hn (n : ℕ) : (t n).Nonempty := by
    obtain ⟨b,hb,hc⟩ := (mem_hit L y r (path L y r n x) x).mp (hit_path L y hy r hr x hx n)
    exact ⟨(x,b),⟨hb,rfl⟩,hc⟩
  have hcl (n : ℕ) : IsClosed (t n) :=
    (hL.isClosed.inter (isClosed_singleton.preimage continuous_fst)).inter
      ((closed_cell y r _).preimage continuous_snd)
  have hco : IsCompact (t 0) := hL.of_isClosed_subset (hcl 0) (fun _ hz=>hz.1.1)
  obtain ⟨⟨a,b⟩,hab⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun _ _ hz=>⟨hz.1,hz.2.1⟩) hn hco hcl
  have h0 : (a,b)∈t 0 := mem_iInter.mp hab 0
  have hax : a=x := h0.1.2
  subst a
  refine ⟨b,h0.1.1,fun n=>?_⟩
  have h1 : (x,b)∈t (n+1) := mem_iInter.mp hab (n+1)
  have hd : dist b (y (next L y r (path L y r n x) x))≤r (path L y r n x).length := h1.2.2
  rwa [path_length] at hd

variable [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [Nonempty Y]

theorem exists_measurable_section (L : Set (X×Y)) (hL : IsCompact L) :
    ∃ f : (Prod.fst '' L)→Y,Measurable f ∧ ∀ x,(x.val,f x)∈L := by
  let y := TopologicalSpace.denseSeq Y
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n : ℕ) : 0<r n := pow_pos (by norm_num) _
  have hR : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h (x : Prod.fst '' L) := branch_point L hL y (TopologicalSpace.denseRange_denseSeq Y) r hr x.val x.property
  let f (x : Prod.fst '' L) := (h x).choose
  let F (n : ℕ) (x : Prod.fst '' L) := y (next L y r (path L y r n x.val) x.val)
  have hf (n : ℕ) : Measurable (F n) := (measurable_of_countable y).comp
    ((measurable_index L hL y r n).comp measurable_subtype_coe)
  refine ⟨f,measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun x=>?_),fun x=>(h x).choose_spec.1⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hR.eventually (gt_mem_nhds hε)] with n hn
  exact (dist_comm (F n x) (f x) ▸ (h x).choose_spec.2 n).trans_lt hn

end MultiplicativeConvolutions.CompactFiberSelection
