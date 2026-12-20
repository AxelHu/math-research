import ConditionalPowers.OriginalDustBaire
import ConditionalPowers.OriginalDustSubcritical
import ConditionalPowers.OriginalDustLower
import ConditionalPowers.OriginalDustSlope
import Mathlib.Tactic
noncomputable section
open Set Filter Topology Real Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustDimension
open OriginalDustSource FibreMeasure
/-- A dense residual family in (1,2), not just a single sampled parameter. At every point of the projected four-corner attractor the original Bernoulli pushforward has local dimension exactly one, although the attractor has zero length. -/
theorem residual {t:ℝ} (ht:t∈Ioo (1:ℝ) 2) (good:t∈OriginalDustBaire.R):
    volume (K t)=0 ∧ (∀ x∈K t,Tendsto (localSlope (law t) x) (𝓝[>] 0) (𝓝 1)) ∧ exactLocal (law t) 1:=by
  obtain ⟨nul,h⟩:=OriginalDustBaire.read ⟨ht.1.le,ht.2.le⟩ good
  have pos:0≤t:=le_trans zero_le_one ht.1.le
  have every (x:ℝ) (hx:x∈K t):Tendsto (localSlope (law t) x) (𝓝[>] 0) (𝓝 1):=by
    apply OriginalDustSlope.one x (fun _ p q=>OriginalDustLower.lower pos ht.2.le hx p q)
    intro s hs sl
    obtain ⟨C,cp,cap⟩:=OriginalDustSubcritical.cap pos ht.2.le h hs sl
    exact ⟨C,cp,cap x⟩
  exact ⟨nul,every,(carried t).mono every⟩
theorem exists_scalar:∃ t∈Ioo (1:ℝ) 2,volume (K t)=0 ∧ exactLocal (law t) 1:=by
  obtain ⟨t,ht,mem⟩:=OriginalDustBaire.residualDense.inter_open_nonempty (Ioo (1:ℝ) 2) isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
  have r:=residual ht mem
  exact ⟨t,ht,r.1,r.2.2⟩
#print axioms residual
#print axioms exists_scalar
end ConditionalPowers.OriginalDustDimension
