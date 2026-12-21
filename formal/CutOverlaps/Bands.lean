import CutOverlaps.ProductClusters
import CutOverlaps.ClusterScale

/-! Metric splitting on a finite alphabet. The largest dyadic
scale index still covering the node has a nontrivial component
cut. Only the number of possible words enters the gap. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps.Components

variable {I M : Type*} [Fintype I] [PseudoMetricSpace M]
    {x : I → M} {U : Set I} {lo hi k : ℕ}

def spans (x : I → M) (U : Set I) (k : ℕ) :=
  ∀ u ∈ U, ∀ v ∈ U, dist (x u) (x v) ≤ tolerance k

def mesh (I : Type*) [Fintype I] (k : ℕ) :=
  tolerance ((k+1:ℕ):ℝ) / (Fintype.card I : ℝ)

theorem mesh_pos [Nonempty I] (k : ℕ) : 0 < mesh I k :=
  div_pos (tolerance_pos _) (Nat.cast_pos.mpr Fintype.card_pos)

omit [Fintype I] in
theorem last_span (order : lo ≤ hi) (start : spans x U lo) (stop : ¬ spans x U hi) :
    ∃ k, lo ≤ k ∧ k < hi ∧ spans x U k ∧ ¬ spans x U (k+1) := by
  let t := (Finset.Icc lo hi).filter (spans x U)
  have ne : t.Nonempty := ⟨lo,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,order⟩,start⟩⟩
  let k := t.max' ne
  have mem : k ∈ t := Finset.max'_mem _ ne
  obtain ⟨bounds,hk⟩ := Finset.mem_filter.mp mem
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp bounds
  have lt := high.lt_of_ne (fun eq => stop (eq ▸ hk))
  refine ⟨k,low,lt,hk,fun h => ?_⟩
  have next : k+1 ∈ t := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨low.trans (Nat.le_succ _),lt⟩,h⟩
  exact (Nat.lt_succ_self k).not_ge (Finset.le_max' _ _ next)

theorem metric_cut [Nonempty I] (miss : ¬ spans x U (k+1)) :
    ∃ B : Set I, (U ∩ B).Nonempty ∧ (U ∩ Bᶜ).Nonempty ∧
      ∀ u ∈ B, ∀ v ∈ Bᶜ, mesh I k < dist (x u) (x v) := by
  unfold spans at miss
  push Not at miss
  obtain ⟨u,hu,v,hv,far⟩ := miss
  let B := {w | cluster x (mesh I k) w = cluster x (mesh I k) u}
  have off : v ∉ B := by
    intro hv'
    have h := bounded (mesh_pos (I := I) k).le
      (show cluster x (mesh I k) u = cluster x (mesh I k) v from Eq.symm hv')
    rw [mesh,mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'] at h
    exact far.not_ge h
  refine ⟨B,⟨u,hu,rfl⟩,⟨v,hv,off⟩,?_⟩
  intro i hi j hj
  exact separated (fun e => hj (e.symm.trans hi))

end CutOverlaps.Components
