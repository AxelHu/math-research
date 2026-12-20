import SeparatedIndicators.Separation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
At a maximum of a linear functional minus the largest of finitely many
costs, only the active costs are needed in the support inequality.
-/

noncomputable section
namespace SeparatedIndicators
open Filter Topology Finset

variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem eventually_below {f : ℝ → ℝ} {d c b : ℝ} (hf : HasDerivAt f d 0) (hb : f 0 ≤ b)
    (hc : f 0 = b → d < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < b+t*c := by
  rcases hb.eq_or_lt with he|he
  · have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    filter_upwards [hl.eventually (gt_mem_nhds (hc he)),self_mem_nhdsWithin]
      with t ht ht'
    change 0 < t at ht'
    change slope f 0 t < c at ht
    rw [slope_def_field,sub_zero,div_lt_iff₀ ht',he] at ht
    linarith only [ht]
  · have hg : ContinuousAt (fun t : ℝ => b+t*c) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact (hf.continuousAt.eventually_lt hg (by simpa using he)).filter_mono
      nhdsWithin_le_nhds

theorem active_direction {f : α → ℝ → ℝ} {g : α → ℝ} {c b : ℝ}
    (hf : ∀ a, HasDerivAt (f a) (g a) 0) (hb : ∀ a, f a 0 ≤ b)
    (hmax : ∀ t > 0, ∃ a, b+t*c ≤ f a t) :
    ∃ a, f a 0 = b ∧ c ≤ g a := by
  by_contra! hn
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, f a t < b+t*c :=
    eventually_all.mpr fun a => eventually_below (hf a) (hb a) (hn a)
  obtain ⟨t,ht,hh⟩ := (hl.and self_mem_nhdsWithin).exists
  obtain ⟨a,ha⟩ := hmax t hh
  exact ha.not_gt (ht a)

theorem active_support {C : α → (ι → ℝ) → ℝ} {g : α → ι → ℝ} {x c : ι → ℝ} {b : ℝ}
    (hb : ∀ a, C a x ≤ b)
    (hf : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∀ a,
      HasDerivAt (fun t : ℝ => C a (fun i => x i + t*v i)) (∑ i, v i*g a i) 0)
    (hmax : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∀ t > 0,
      ∃ a, b+t*(∑ i, v i*c i) ≤ C a (fun i => x i + t*v i)) :
    ∃ (δ : Type) (_ : Fintype δ) (π : δ → ℝ) (a : δ → α),
      (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ (∀ j, C (a j) x = b) ∧
        ∀ i, c i ≤ ∑ j, π j*g (a j) i := by
  classical
  have hs : supported c (fun a : {a // C a x = b} => g a) := by
    intro v hv
    let f := fun a (t : ℝ) => C a (fun i => x i + t*v i)
    have hz (a) : f a 0 = C a x := by simp [f]
    obtain ⟨a,ha,ht⟩ := active_direction (f := f)
      (g := fun a => ∑ i, v i*g a i) (hf v hv)
      (fun a => (hz a).trans_le (hb a)) (hmax v hv)
    exact ⟨⟨a,(hz a).symm.trans ha⟩,ht⟩
  obtain ⟨δ,inst,π,a,hπ,hp,he⟩ := mixture_domination hs
  exact ⟨δ,inst,π,fun j => (a j).1,hπ,hp,fun j => (a j).2,he⟩

end SeparatedIndicators
