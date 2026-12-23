import CutOverlaps.HistorySetsSeparate

/-! A separated pair of sufficiently long words can always be
chosen to preserve the scalar geometry. Thus even positivity of
Hausdorff dimension follows from the same stationary result. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

namespace Core
variable (c : Core F K)
include c

theorem pair (shape : Shape Ω f D) (N : ℕ) :
    ∃ n ≥ N, ∃ u ∈ level F n, ∃ v ∈ level F n,
      u ≠ v ∧ Apart K u v ∧ Chosen {u,v} D := by
  obtain ⟨L,all⟩ := eventually_atTop.mp c.disjoint_blocks
  obtain ⟨n,large,u,hu,rotation⟩ := shape.sample F (max L N + 1)
  obtain ⟨v,hv,sep⟩ := all n (by omega) u hu
  have ne : u ≠ v := by
    obtain ⟨x,hx⟩ := c.live
    rintro rfl
    exact sep _ hx _ hx rfl
  have sub : ({u,v} : Finset _) ⊆ level F n :=
    Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  refine ⟨n,by omega,u,hu,v,hv,ne,sep,⟨u,by simp⟩,sep.pair.blocks c sub,?_,?_⟩
  · intro x hx
    by_cases fixed : act u x = x
    · have hit := c.fixed hu (by omega) hx fixed
      exact ⟨v,by simp,fun eq => sep _ hit _ hit (fixed.trans eq.symm)⟩
    exact ⟨u,by simp,fixed⟩
  intro two
  obtain ⟨x,hx,fix,nr⟩ := rotation two
  exact Chosen.nonreal_letter u (by simp) hx fix nr

theorem positive_dimension (shape : Shape Ω f D) : 0 < dimH K := by
  obtain ⟨q⟩ := c.control
  obtain ⟨n,long,u,hu,v,hv,ne,_,good⟩ := c.pair shape (q.N+1)
  have sub : ({u,v} : Finset _) ⊆ level F n :=
    Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have lhs := Real.continuous_const_rpow q.pos.ne'
  have rhs := (Real.continuous_const_rpow (c.pos hu).ne').add
    (Real.continuous_const_rpow (c.pos hv).ne')
  have near : ∀ᶠ s : ℝ in 𝓝 0, q.C^s < scale K u^s + scale K v^s :=
    by
      filter_upwards [(lhs.tendsto 0).eventually (gt_mem_nhds (show _ < (3:ℝ)/2 by norm_num)),
        (rhs.tendsto 0).eventually (lt_mem_nhds (show (3:ℝ)/2 < _ by norm_num))]
        with _ left right using lt_trans left right

  have use : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < D ∧ q.C^s < scale K u^s + scale K v^s := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds shape.positive),
      eventually_nhdsWithin_of_eventually_nhds near] with s pos cap large
    exact ⟨pos,cap,large⟩
  obtain ⟨s,hs,cap,large⟩ := use.exists
  refine (ENNReal.ofReal_pos.mpr hs).trans_le (good.lower c shape q sub
    (by omega) (by omega) hs.le cap.le ?_)
  simpa [part,ne] using large.le

theorem pos_real (shape : Shape Ω f D) : 0 < (dimH K).toReal := by
  have bound := (Covers.dimH_le_lower K).trans ((Covers.lower_le_upper K).trans (c.cap shape))
  exact ENNReal.toReal_pos (c.positive_dimension shape).ne'
    (ne_of_lt (bound.trans_lt ENNReal.ofReal_lt_top))

end Core

end CutOverlaps.History.Sets
