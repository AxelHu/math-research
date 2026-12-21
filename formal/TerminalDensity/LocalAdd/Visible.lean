import TerminalDensity.LocalAdd.Assemble

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

namespace Samples
variable {s : Samples} {b : ℝ}

/-- Every neighbourhood of the horizon carries a fixed amount of
activity for all sufficiently long samples. -/
def Visible (s : Samples) (b : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < b → b < v →
    ∃ r > 0, ∀ᶠ n in atTop, r ≤ prim (s.active n) v - prim (s.active n) u

theorem View.live (a : s.View) (hb : 0 < b) (hv : s.Visible b) : b ∈ used a.M := by
  by_contra hn
  have hc : (used a.M)ᶜ ∈ 𝓝 b := (closed_used a.M).isOpen_compl.mem_nhds hn
  obtain ⟨u,v,hh,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  have hu : max 0 u < b := max_lt hb hh.1
  obtain ⟨r,hr,he⟩ := hv _ _ (le_max_left 0 u) hu hh.2
  have hl := ge_of_tendsto ((a.ctr v).sub (a.ctr (max 0 u)))
    (a.inc.tendsto_atTop.eventually he)
  have hn' : EmptyOn (used a.M) (max 0 u) v := by
    intro x hx
    exact hs ⟨(le_max_right _ _).trans_lt hx.1,hx.2⟩
  have hf := flat a.hm (hu.trans hh.2).le (a.hm.no_mass (le_max_left _ _) hn')
  linarith only [hf,hl,hr]

/-- Passing to a prescribed infinite subset of horizons preserves
all the finite-array limits. -/
theorem view_frequently (s : Samples) {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ v : s.View, ∀ n, P (v.seq n) := by
  obtain ⟨φ,hφ,hP⟩ := extraction_of_frequently_atTop h
  obtain ⟨σ,f,hi,hf,ht⟩ := profile_subsequence_all
    (f := fun r n => s.family r (φ n)) (fun r n => s.family_profile r (φ n))
  refine ⟨⟨φ ∘ σ,hφ.comp hi,f (.inl false),f (.inl true),fun i k => f (.inr (i,k+1)),
    fun i => f (.inr (i,0)),hf (.inl false),hf (.inl true),fun i k => hf (.inr (i,k+1)),
    fun i => hf (.inr (i,0)),ht (.inl false),ht (.inl true),
    fun i k => ht (.inr (i,k+1)),fun i => ht (.inr (i,0))⟩,?_⟩
  exact fun n => hP (σ n)

end Samples

end TerminalDensity.LocalAdd
