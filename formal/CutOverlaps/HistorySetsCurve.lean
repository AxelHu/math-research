import CutOverlaps.HistorySetsGrid
import CutOverlaps.HistorySetsDetection

/-! A compact subset of a possibly disconnected real-analytic
invariant curve has upper box dimension at most one. No global
line coordinate or connectedness of the curve is needed. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


namespace Cap
variable {s : ℝ} {U V : Set ℂ}

theorem curve {Γ : Set ℂ} (reg : RegularCurve Γ) (compact : IsCompact K)
    (sub : K ⊆ Γ) : Nets K 1 := by
  apply compact.induction_on (p := fun U => Nets U 1)
    (Nets.empty _) (fun _ _ h q => q.mono h) (fun _ _ p q => p.union q)
  intro x hx
  obtain ⟨V,l,r,γ,ρ,op,hv,_,an,_,img,cont,left⟩ := reg x (sub hx)
  have hit : x ∈ γ '' Ioo l r := by rw [img]; exact ⟨sub hx,hv⟩
  obtain ⟨t,ht,rfl⟩ := hit
  obtain ⟨M,S,near,lip⟩ := (an t ht).hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp near
  let J := Icc (t-δ/2) (t+δ/2)
  have cover : J ⊆ S := by
    apply Subset.trans _ small
    rw [Real.ball_eq_Ioo]
    exact fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have nj : J ∈ 𝓝 (ρ (γ t)) := by
    rw [left ht]
    exact Icc_mem_nhds (by linarith) (by linarith)
  have within : ρ ⁻¹' J ∈ 𝓝 (γ t) :=
    (cont.continuousAt (op.mem_nhds hv)) nj
  refine ⟨γ '' J,?_,arc (by linarith) (lip.mono cover)⟩
  have local₁ : V ∈ 𝓝[K] (γ t) := mem_nhdsWithin_of_mem_nhds (op.mem_nhds hv)
  have local₂ : ρ ⁻¹' J ∈ 𝓝[K] (γ t) := mem_nhdsWithin_of_mem_nhds within
  filter_upwards [self_mem_nhdsWithin,local₁,local₂] with y hy openY param
  have h : y ∈ γ '' Ioo l r := by rw [img]; exact ⟨sub hy,openY⟩
  obtain ⟨u,hu,rfl⟩ := h
  change ρ (γ u) ∈ J at param
  rw [left hu] at param
  exact mem_image_of_mem _ param

theorem contained [Finite A] (F : OpenFamily Ω f) (ho : o ∈ Ω) {Γ : Set ℂ}
    (live : Γ.Nonempty) (inside : Γ ⊆ Ω) (closed : IsOpen (Ω \ Γ))
    (inv : ∀ g ∈ range f, MapsTo g Γ Γ) : attractor f o ⊆ Γ := by
  obtain ⟨z,hz⟩ := live
  rintro _ ⟨w,rfl⟩
  have conv := converges F (inside hz) w
  rw [←independent F ho (inside hz) w] at conv
  by_contra ne
  have hit := conv.eventually (closed.mem_nhds ⟨Sets.inside F ho (mem_range_self _),ne⟩)
  obtain ⟨n,_,bad⟩ := hit.exists
  exact bad (Components.compose_invariant (fun i => inv _ (mem_range_self i)) n w hz)

theorem axis [Finite A] (F : OpenFamily Ω f) (ho : o ∈ Ω)
    (inv : InvariantCurve Ω (range f)) :
    upperBox (attractor f o) ≤ ENNReal.ofReal 1 := by
  obtain ⟨_,live,inside,closed,reg,maps⟩ := inv
  exact upper_le _ zero_le_one
    (curve reg (Sets.compact F ho) (contained F ho live inside closed maps)).uniform

end Cap

end CutOverlaps.History.Sets
