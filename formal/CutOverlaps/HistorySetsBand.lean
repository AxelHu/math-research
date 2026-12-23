import CutOverlaps.HistorySetsTiles
import CutOverlaps.HistorySetsScale

/-! The derivative and divided-difference distortion library for
strict contractions, applied to the entire band of block lengths. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] {F : OpenFamily Ω f} {L : ℕ}

namespace Core
variable (c : Core F K)
include c

def Strict (a : Function.End Ω) (K : Set ℂ) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist (act a x) (act a y) < dist x y) ∧
  (∀ x ∈ K, slope a x < 1)

theorem eventually_strict :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ level F n, Strict a K := by
  filter_upwards [eventual_contraction F c.compact c.sub] with n small
  intro a ha
  obtain ⟨w,len,rfl⟩ := (mem_level F).mp ha
  refine ⟨?_,?_⟩
  · intro x hx y hy ne
    rw [read_word F w (c.sub hx),read_word F w (c.sub hy)]
    exact (small w len).1 x hx y hy ne
  intro x hx
  have eq : act (read F w) =ᶠ[𝓝 x] RealMultipliers.word f w :=
    mem_of_superset (F.op.mem_nhds (c.sub hx)) fun _ h => read_word F w h
  rw [slope,eq.deriv_eq]
  exact (small w len).2 x hx

theorem data (small : ∀ n ≥ L, ∀ a ∈ level F n, Strict a K) :
    Nonempty (Distortion.Data (family (tiles F L)) K) := by
  let g := family (tiles F L)
  have analytic (u : ↥(tiles F L)) : AnalyticOnNhd ℂ (g u) K := by
    obtain ⟨_,_,ha⟩ := tile_level F u
    exact (hol F ha).mono c.sub
  have forward (u : ↥(tiles F L)) : MapsTo (g u) K K := by
    obtain ⟨_,_,ha⟩ := tile_level F u
    exact c.maps ha
  obtain ⟨C,ρ,pos,lt,bound⟩ := Distortion.common (g := g) (Z := K) fun u => by
    obtain ⟨n,hn,ha⟩ := tile_level F u
    have strict := small n hn u.val ha
    exact Distortion.uniform_secant c.compact (analytic u)
      (fun x hx => ⟨c.positive ha hx,strict.2 x hx⟩) ((inj F ha).mono c.sub) strict.1
  exact ⟨C,pos,ρ,lt,c.compact,forward,fun u x hx => (analytic u x hx).differentiableAt,bound⟩

theorem band :
    ∃ L : ℕ, 0 < L ∧ Nonempty (Distortion.Data (family (tiles F L)) K) := by
  obtain ⟨N,small⟩ := eventually_atTop.mp c.eventually_strict
  exact ⟨N+1,Nat.succ_pos _,c.data fun n hn => small n (by omega)⟩

end Core

end CutOverlaps.History.Sets
