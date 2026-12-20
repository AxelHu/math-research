import HolomorphicOverlaps.PlaneChange

/-!
# Reading motion on the entire closed physical domain

Classes can be formed on a compact set strictly inside the domain.
A lower test at a boundary point still produces the required motion
of a representative on the interior test set.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set

variable {ι I : Type*} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  {δ μ : ℝ} {R : ℂ → ℂ} {k M : ℕ} {E : I → Prop} {p : I → I}
  {P : I → ℂ → ℂ} {C : Cut I}

def Monitor.width (g : Monitor Ω O K φ) (M : ℕ) : ℕ :=
  g.expose * (M * g.expose) + 1

lemma Monitor.width_pos (g : Monitor Ω O K φ) : 0 < g.width M :=
  Nat.succ_pos _

lemma Monitor.motion (g : Monitor Ω O K φ) (h : State O R δ)
    (hd : δ ≤ 1/2) (hu : (1/2 : ℝ)^k ≤ μ)
    (hm : ∃ x ∈ closure Ω, μ < ‖R x - x‖) :
    Moves Ω K R ((1/2 : ℝ)^(g.expose*k)) := by
  refine ⟨h.analytic.mono g.domain.sub, ?_⟩
  by_contra! ht
  obtain ⟨x, hx, hm⟩ := hm
  have hb : Propagation.UnitBound O (fun z => R z - z) :=
    ⟨h.analytic.differentiableOn.sub differentiableOn_id,
      fun y hy => (h.near y hy).trans (by linarith)⟩
  exact hm.not_ge ((g.read _ hb k ht x hx).trans hu)

lemma Monitor.last [Fintype I] [Nonempty I] (g : Monitor Ω O K φ) (hk : 0 < k)
    (hC : Binning E p P K ((1/2 : ℝ)^(g.width M*k)) C)
    (hl : ∀ i, E i → ∀ x ∈ closure Ω, ‖P i x - x‖ ≤ (1/2 : ℝ)^(2*(g.width M*k))) :
    ∃ p, ∀ i, E i → C.label i = p := by
  by_cases he : ∃ j, E j
  · obtain ⟨j, hj⟩ := he
    refine ⟨C.label j, fun i hi => hC.nearby i hi j hj ?_⟩
    intro z hz
    have hz' : z ∈ closure Ω := subset_closure (g.subset hz)
    have hu := hl i hi z hz'
    rw [norm_sub_rev] at hu
    exact (norm_sub_le_norm_sub_add_norm_sub (P j z) z (P i z)).trans
      ((add_le_add (hl j hj z hz') hu).trans (finish_budget (Nat.mul_pos g.width_pos hk)))
  exact ⟨Classical.arbitrary _, fun i hi => (he ⟨i, hi⟩).elim⟩

end HolomorphicOverlaps.History
