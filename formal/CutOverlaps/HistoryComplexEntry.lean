import CutOverlaps.HistoryComplexSections
import HolomorphicOverlaps.PlaneProportional

/-! A word with a fixed point and relatively compact image has that
fixed point in every nonempty compact invariant observation. Every
open invariant neighborhood of the point captures a common iterate. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Function

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

def Trapped (Δ : Set ℂ) (F : ℂ → ℂ) :=
  ∃ L, IsCompact L ∧ L ⊆ Δ ∧ MapsTo F Δ L

theorem trapped_word (letters : ∀ i, Regular Δ (φ i))
    (traps : ∀ i, Trapped Δ (φ i)) (ne : w ≠ []) :
    Trapped Δ (AnalyticOverlaps.Field.word φ w) := by
  induction w with
  | nil => exact (ne rfl).elim
  | cons i w ih =>
    by_cases h : w = []
    · subst w
      exact traps i
    obtain ⟨L,hL,sub,inside⟩ := ih h
    exact ⟨L,hL,sub,inside.comp (letters i).maps⟩

theorem Trapped.fixed (trap : Trapped Δ F) (op : IsOpen Δ) (conn : IsPreconnected Δ)
    (reg : Regular Δ F) (ho : o ∈ Δ) (fix : F o = o)
    (closed : IsClosed E) (live : E.Nonempty) (sub : E ⊆ Δ) (inv : MapsTo F E E) : o ∈ E := by
  obtain ⟨L,hL,inside,maps⟩ := trap
  obtain ⟨x,hx⟩ := live
  have limit := reg.approaches op conn hL inside maps ho fix (sub hx)
  exact closed.mem_of_tendsto limit (Eventually.of_forall fun n => inv.iterate n hx)

theorem Trapped.entry (trap : Trapped Δ F) (op : IsOpen Δ) (conn : IsPreconnected Δ)
    (reg : Regular Δ F) (ho : o ∈ Δ) (fix : F o = o)
    (openΩ : IsOpen Ω) (center : o ∈ Ω) (inv : MapsTo F Ω Ω) :
    ∃ n : ℕ, MapsTo (F^[n]) Δ Ω := by
  obtain ⟨L,hL,inside,maps⟩ := trap
  let U := fun n : ℕ => interior (F^[n] ⁻¹' Ω)
  have cover : L ⊆ ⋃ n, U n := by
    intro x hx
    have limit := reg.approaches op conn hL inside maps ho fix (inside hx)
    obtain ⟨n,hn⟩ := (limit.eventually (openΩ.mem_nhds center)).exists
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact ((reg.iterates n).analytic x (inside hx)).continuousAt.preimage_mem_nhds
      (openΩ.mem_nhds hn)
  have mono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n
    apply interior_mono
    intro x hx
    rw [mem_preimage,iterate_succ_apply']
    exact inv hx
  obtain ⟨n,hn⟩ := hL.elim_directed_cover U (fun _ => isOpen_interior) cover mono.directed_le
  refine ⟨n+1,fun x hx => ?_⟩
  rw [iterate_succ_apply]
  exact (interior_subset (s := F^[n] ⁻¹' Ω)) (hn (maps hx))

end CutOverlaps.History
