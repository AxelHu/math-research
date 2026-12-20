import ConditionalPowers.OriginalReturnFibreCount

/-! The margin estimate on any compact subregion. Only the plane
cover is imported here as a geometric hypothesis. The separation
scale and exponent cost are fixed before choosing the sample and
are uniform in the full product test space. -/

noncomputable section
open Set Real Metric Filter Topology
open scoped Classical NNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation EntropyFromLabels

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : Sources F}

namespace Axes

theorem margin (A : S.Axes) {K O : Set F} (ou : IsOpen O)
    (compact : IsCompact K) (inside : K ⊆ O) {G : F → Y}
    (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, ∀ᶠ t : ℝ in atTop,
      ∀ m : ℕ, ∀ x : Fin m → S.Product,
      (∀ a i, x a i ∈ carrier (S.arm i)) → (∀ a, S.e (x a) ∈ K) →
      (∀ a c, a ≠ c → b * exp (-t) < dist (G (S.e (x a))) (G (S.e (x c)))) →
      ∀ p : Fin m → ℝ, (∀ a, 0 < p a) → ∑ a, p a = 1 →
        ∀ P : S.Test, ∑ a, sh (p a) ≤ t*P.rank O G + M +
          ∑ i, A.observed x p t i (P.V i) := by
  obtain ⟨δ,hδ,s⟩ := compact.exists_cthickening_subset_open ou inside
  have comp : IsCompact (cthickening δ K) := compact.cthickening
  have loc : LocallyLipschitzOn (cthickening δ K) G := by
    intro x hx
    obtain ⟨C,U,hU,lip⟩ := (an x (s hx)).contDiffAt.exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,lip⟩
  obtain ⟨L,lip⟩ := loc.exists_lipschitzOnWith_of_compact comp
  obtain ⟨M,hM⟩ := cover _ comp s
  have pos : 0 < A.separation L := by
    have h := A.scale_nonneg
    unfold separation
    positivity
  refine ⟨A.separation L,pos,M,?_⟩
  have lim : Tendsto (fun t => A.scale * exp (-t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul A.scale
  filter_upwards [eventually_gt_atTop 1,lim.eventually (gt_mem_nhds hδ)] with t ht h
  intro m x hx hk sep p hp hs P
  have count := A.fibre_count lip P h.le (exp_pos (t*P.rank O G+M)).le
    (fun y => hM P y t ht) hx hk sep
  have ent := bounded_label_entropy (fun a => A.reading t P (x a)) hp hs
    (exp_pos (t*P.rank O G+M)) count
  rw [log_exp] at ent
  exact ent

end Axes

end ConditionalPowers.OriginalReturnProducts.Sources
