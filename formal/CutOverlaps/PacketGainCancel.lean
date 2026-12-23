import DistinctPressure.PressureGenerators
import Mathlib.Analysis.Analytic.Uniqueness

/-! Cancellation of an arbitrary common inner product from equality
on the unit interval. No uniform inverse estimate is involved. -/

noncomputable section
open Set Filter Topology
namespace DistinctPressure.PacketGain
open Pressure Pressure.Interval
open scoped Classical Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] (G : Generators σ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    {n m k : ℕ} {g h : LipEnd unitInterval}

def evaluate (g : LipEnd unitInterval) (x : unitInterval) : ℝ :=
  ((g • x : unitInterval) : ℝ)

theorem continuous_evaluate (g : LipEnd unitInterval) : Continuous (evaluate g) := by
  have lip : LipschitzWith ⟨LipEnd.scale g,LipEnd.scale_nonneg g⟩
      (fun x : unitInterval => g • x) := LipschitzWith.of_dist_le_mul (LipEnd.dist_le g)
  exact continuous_subtype_val.comp lip.continuous

theorem image_live {d : LipEnd unitInterval} (pos : 0 < LipEnd.scale d) :
    (interior (range (evaluate d))).Nonempty := by
  have several : (range (evaluate d)).Nontrivial := by
    by_contra small
    apply pos.not_ge
    refine LipEnd.scale_le le_rfl fun x y => ?_
    have same : d • x = d • y := by
      apply Subtype.ext
      by_contra different
      exact small ⟨evaluate d x,mem_range_self _,evaluate d y,mem_range_self _,different⟩
    rw [same,dist_self,zero_mul]
  obtain ⟨x,hx,y,hy,lt⟩ := several.exists_lt
  obtain ⟨z,left,right⟩ := exists_between lt
  have cover := (isPreconnected_range (continuous_evaluate d)).Icc_subset hx hy
  refine ⟨z,interior_mono cover ?_⟩
  rw [interior_Icc]
  exact ⟨left,right⟩

private theorem split {α : Type*} [Monoid α] (S : System α)
    {n : ℕ} {g : α} (hg : g ∈ S.maps (n+1)) :
    ∃ a ∈ S.letters, ∃ b ∈ S.maps n, a * b = g := by
  rw [System.maps,pow_succ'] at hg
  exact Finset.mem_mul.mp hg

include analytic

theorem analytic_product (hg : g ∈ G.family.system.maps n) :
    ∃ f : ℝ → ℝ, Extends (fun x => g • x) f ∧ AnalyticOnNhd ℝ f unitInterval := by
  induction n generalizing g with
  | zero =>
    have he : g = 1 := Finset.mem_one.mp (by simpa only [System.maps,pow_zero] using hg)
    subst g
    exact ⟨id,⟨fun _ => rfl,fun _ _ => differentiableAt_id⟩,fun _ _ => analyticAt_id⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := split _ hg
    obtain ⟨i,rfl⟩ := G.mem_letters.mp ha
    obtain ⟨v,hv,regular⟩ := ih hb
    refine ⟨G.map i ∘ v,(G.extends_map i).compose hv,(analytic i).comp regular ?_⟩
    intro x hx
    rw [← show evaluate b ⟨x,hx⟩ = v x from hv.agrees ⟨x,hx⟩]
    exact (b • (⟨x,hx⟩ : unitInterval) : unitInterval).property

theorem cancel_inner (hg : g ∈ G.family.system.maps n) (hh : h ∈ G.family.system.maps m)
    {d : LipEnd unitInterval} (pos : 0 < LipEnd.scale d) :
    g * d = h * d ↔ g = h := by
  refine ⟨?_,fun e => by rw [e]⟩
  intro eq
  obtain ⟨f,ef,af⟩ := analytic_product G analytic hg
  obtain ⟨v,ev,av⟩ := analytic_product G analytic hh
  have agree : EqOn f v (range (evaluate d)) := by
    rintro _ ⟨x,rfl⟩
    have atx := LipEnd.extensional.mp eq x
    rw [mul_smul,mul_smul] at atx
    exact (ef.agrees (d • x)).symm.trans ((congrArg Subtype.val atx).trans (ev.agrees (d • x)))
  obtain ⟨z,hz⟩ := image_live pos
  have inside : range (evaluate d) ⊆ unitInterval := by
    rintro _ ⟨x,rfl⟩
    exact (d • x : unitInterval).property
  have same := af.eqOn_of_preconnected_of_eventuallyEq av isPreconnected_Icc
    (inside (interior_subset hz))
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hz) (fun _ h => agree h))
  exact LipEnd.extensional.mpr fun x => Subtype.ext
    ((ef.agrees x).trans ((same x.property).trans (ev.agrees x).symm))

end DistinctPressure.PacketGain
