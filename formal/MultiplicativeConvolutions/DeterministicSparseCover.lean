import MultiplicativeConvolutions.SmallBadPatternCount
import MultiplicativeConvolutions.ActualSparsePhaseBounds
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Turn the discrete count of distinct first bins into a genuine
cover of a continuum of tested frequencies by intervals with
fixed radius. One representative is chosen per occupied first bin. -/
noncomputable section
namespace MultiplicativeConvolutions.DeterministicSparseCover
open Set Finset Metric
open MultiplicativeConvolutions
open MultiplicativeConvolutions.SmallBadPatternCount
open MultiplicativeConvolutions.ActualSparsePhaseBounds

theorem rounded_frequency_cover {n k : ℕ} (hk : k≤n) (U : Set ℝ)
    (v : ℝ→Fin (n+1)→ℝ) (c : Fin n→ℝ) (A : Fin n→Finset ℤ)
    (terminal initial : Finset ℤ) (bad : ℝ→Finset (Fin n))
    (hB : ∀ ξ∈U,(bad ξ).card≤k)
    (hInit : ∀ ξ∈U,round (v ξ 0)∈initial)
    (hT : ∀ ξ∈U,round (v ξ (Fin.last n))∈terminal)
    (hR : ∀ ξ∈U,∀ j∈bad ξ,correction (c j) (v ξ j.castSucc) (v ξ j.succ)∈A j)
    (hZ : ∀ ξ∈U,∀ j∉bad ξ,correction (c j) (v ξ j.castSucc) (v ξ j.succ)=0)
    {Δ : ℝ} (hΔ : Δ≠0) (hPhase : ∀ ξ∈U,v ξ 0=ξ*Δ)
    (K : ℕ) (hK : 1≤K) (hAK : ∀ j,(A j).card≤K)
    {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ≤1) :
    ∃ bins : Finset ℤ,(bins.card:ℝ)≤(terminal.card:ℝ)*(K:ℝ)^k*((1+θ)^n/θ^k) ∧
      ∀ ξ∈U,∃ z∈bins,|ξ-(z:ℝ)/Δ|≤1/(2*|Δ|) := by
  classical
  let bins := initial.filter fun z=>∃ ξ∈U,round (v ξ 0)=z
  have H (z : bins) : ∃ ξ∈U,round (v ξ 0)=z.1 := (Finset.mem_filter.mp z.2).2
  choose w hw hBin using H
  have hInjective : Function.Injective (fun z : bins=>round (v (w z) 0)) := by
    intro a b h
    exact Subtype.ext ((hBin a).symm.trans (h.trans (hBin b)))
  have hCount := variable_bad_links_real_bound hk (fun z : bins=>v (w z)) c A terminal
    (fun z=>bad (w z)) (fun z=>hB _ (hw z)) hInjective (fun z=>hT _ (hw z))
    (fun z=>hR _ (hw z)) (fun z=>hZ _ (hw z)) K hK hAK hθ0 hθ1
  refine ⟨bins,by simpa only [Fintype.card_coe] using hCount,fun ξ hξ=>?_⟩
  let z := round (v ξ 0)
  have hz : z∈bins := Finset.mem_filter.mpr ⟨hInit ξ hξ,⟨ξ,hξ,rfl⟩⟩
  refine ⟨z,hz,?_⟩
  have E : ξ-(z:ℝ)/Δ=(v ξ 0-z)/Δ := by
    dsimp [z]
    rw [hPhase ξ hξ]
    field_simp
  rw [E,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hΔ)).mpr
  have HΔ : (1/(2*|Δ|))*|Δ|=1/2 := by field_simp [abs_ne_zero.mpr hΔ]
  rw [HΔ]
  exact abs_sub_round (v ξ 0)

end MultiplicativeConvolutions.DeterministicSparseCover
