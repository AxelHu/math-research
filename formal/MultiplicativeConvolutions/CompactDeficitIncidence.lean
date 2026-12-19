import MultiplicativeConvolutions.CompactProjectionParameters
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Compactness and positive-mass extraction for the joint
(parameter, projection) deficit incidence, with all depths n≥N retained. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactDeficitIncidence
open Set MeasureTheory
open MultiplicativeConvolutions.CompactProjectionParameters
variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def incidence (K : Set X) (A : X→E→L[ℝ]F) (H : ℕ→(E→L[ℝ]E)→ℝ) (d e l N : ℕ) (q : ℝ) :
    Set (X×(E→L[ℝ]E)) :=
  {z | z.1∈K ∧ z.2∈family d e ∧ rankN ((A z.1).comp (1-z.2))≤l ∧ ∀ n≥N,H n z.2≤q*n}

omit [FiniteDimensional ℝ F] in
theorem compact_incidence (K : Set X) (hK : IsCompact K) (A : X→E→L[ℝ]F) (hA : Continuous A)
    (H : ℕ→(E→L[ℝ]E)→ℝ) (hH : ∀ n,Continuous (H n)) (d e l N : ℕ) (q : ℝ) :
    IsCompact (incidence K A H d e l N q) := by
  let T := E→L[ℝ]E
  have h₁ : IsClosed {z : X×T | rankN ((A z.1).comp (1-z.2))≤l} :=
    (isClosed_rank_le l).preimage ((hA.comp continuous_fst).clm_comp (continuous_const.sub continuous_snd))
  have h₂ : IsClosed {z : X×T | ∀ n≥N,H n z.2≤q*n} := by
    rw [show {z : X×T | ∀ n≥N,H n z.2≤q*n}=⋂ n : {n : ℕ // N≤n},{z | H n.val z.2≤q*n.val} by
      ext z;simp]
    exact isClosed_iInter fun n=>isClosed_le ((hH n.val).comp continuous_snd) continuous_const
  have h₃ := ((hK.prod (compact_family (E:=E) d e)).inter_right h₁).inter_right h₂
  convert h₃ using 1
  ext z
  simp only [incidence,Set.mem_inter_iff,Set.mem_prod,Set.mem_setOf_eq,and_assoc]
  rfl

omit [FiniteDimensional ℝ F] in
theorem compact_base_projection (K : Set X) (hK : IsCompact K) (A : X→E→L[ℝ]F) (hA : Continuous A)
    (H : ℕ→(E→L[ℝ]E)→ℝ) (hH : ∀ n,Continuous (H n)) (d e l N : ℕ) (q : ℝ) :
    IsCompact (Prod.fst '' incidence K A H d e l N q) :=
  (compact_incidence K hK A hA H hH d e l N q).image continuous_fst

theorem positive_countable_piece {Z ι : Type*} [MeasurableSpace Z] [Countable ι] (μ : Measure Z)
    (s : Set Z) (hs : μ s≠0) (T : ι→Set Z) (h : ∀ x∈s,∃ i,x∈T i) :
    ∃ i,μ (T i)≠0 := by
  by_contra! hn
  exact hs (measure_mono_null (fun x hx=>Set.mem_iUnion.mpr (h x hx)) (measure_iUnion_null hn))

end MultiplicativeConvolutions.CompactDeficitIncidence
