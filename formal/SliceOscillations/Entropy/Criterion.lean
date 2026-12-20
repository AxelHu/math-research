import SliceOscillations.Entropy.Small

/-! The entropy conclusion uses the ambient uniformity. A different
observation space may be chosen for each entourage. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Criterion

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

open Dynamics Uniformity UniformSpace

variable {X : Type*} {T : X → X} {F : Set X} {U : SetRel X X}

theorem log_bound {n m : ℕ} {η : ℝ} (p : 0 < n) (t : 0 < m)
    (a : (m:ℝ) ≤ Real.exp (η*n)) :
    ENNReal.log m / n ≤ (η:EReal) := by
  have b : 0 < (m:ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast,ENNReal.log_ofReal,if_neg b.not_ge,
    ← EReal.coe_natCast,← EReal.coe_div,EReal.coe_le_coe_iff]
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),← Real.exp_le_exp,Real.exp_log b]
  exact a

theorem bound (a : MapsTo T F F) (e : F.Nonempty) [U.IsSymm]
    {Q : Type*} [PseudoMetricSpace Q] {f : X → Q}
    (c : IsCompact (f '' F)) (r : Small.Returns T F f) {δ : ℝ} (p : 0 < δ)
    (d : ∀ x y, dist (f x) (f y) < 3*δ → (x,y) ∈ U) :
    coverEntropyEntourage T F (U.comp U) ≤ 0 := by
  by_contra! h
  obtain ⟨η,t,l⟩ := EReal.exists_between_coe_real h
  have z : 0 < η := by exact_mod_cast t
  obtain ⟨n,⟨s,b,g⟩,v⟩ := ((Small.cover a e c r p d z).and (eventually_gt_atTop 0)).exists
  obtain ⟨x,w⟩ := e
  obtain ⟨y,i,_⟩ := b w
  exact l.not_ge ((b.coverEntropyEntourage_le_log_card_div a v.ne').trans
    (log_bound v (Finset.card_pos.mpr ⟨y,i⟩) g))

theorem zero [UniformSpace X] (a : MapsTo T F F) (e : F.Nonempty)
    {Q : ℕ → Type*} [∀ d, PseudoMetricSpace (Q d)] (f : ∀ d, X → Q d)
    (h : ∀ U ∈ 𝓤 X, ∃ d, IsCompact (f d '' F) ∧ Small.Returns T F (f d) ∧ ∃ δ > 0,
      ∀ x y, dist (f d x) (f d y) < 3*δ → (x,y) ∈ U) :
    coverEntropy T F = 0 := by
  refine le_antisymm ?_ (coverEntropy_nonneg T e)
  refine iSup_le fun U => iSup_le fun m => ?_
  obtain ⟨V,v,s,w⟩ := comp_symm_mem_uniformity_sets m
  obtain ⟨j,c,r,δ,p,d⟩ := h V v
  exact (coverEntropyEntourage_antitone T F w).trans (bound a e c r p d)

end SliceOscillations.Entropy.Criterion
