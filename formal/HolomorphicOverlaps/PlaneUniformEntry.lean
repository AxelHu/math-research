import HolomorphicOverlaps.PlaneEquicontinuity

/-!
# One common iterate sends the entire domain into the attracting disk
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {Ω K : Set ℂ} {o μ : ℂ} {F : ℂ → ℂ} {r ρ : ℝ}

theorem Regular.enters (h : Regular Ω F) (hd : IsOpen Ω) (hc : IsPreconnected Ω)
    (hb : Bornology.IsBounded (F '' Ω)) (ho : o ∈ Ω) (hr : 0 < r)
    (ha : Attractor (ball o r) F o μ ρ) :
    ∀ x ∈ Ω, Enters F o r x := by
  let P := Enters F o r
  have hloc (z : ℂ) (hz : z ∈ Ω) : ∀ᶠ w in 𝓝[Ω] z, P z ↔ P w := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (h.close_iterates hd hb hz (half_pos hr))] with w hw
    exact ⟨fun h' => h'.neighbor hr ha hw, fun h' => h'.neighbor hr ha
      (fun n => by rw [dist_comm]; exact hw n)⟩
  intro x hx
  exact (hc.induction₂ (fun u v => P u ↔ P v) hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ho hx).mp
    ⟨0, mem_ball_self hr⟩

theorem Regular.uniform_entry (h : Regular Ω F) (hd : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact K) (hs : K ⊆ Ω) (hm : MapsTo F Ω K)
    (ho : o ∈ Ω) (hr : 0 < r) (ha : Attractor (ball o r) F o μ ρ) :
    ∃ n : ℕ, MapsTo (F^[n]) Ω (ball o r) := by
  let U := fun n : ℕ => interior (F^[n] ⁻¹' ball o r)
  have hb := hk.isBounded.subset hm.image_subset
  have hsub : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n, hn⟩ := h.enters hd hc hb ho hr ha x (hs hx)
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr
      (((h.iterates n).analytic x (hs hx)).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hn))⟩
  have hmono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n
    apply interior_mono
    intro x hx
    rw [mem_preimage, iterate_succ_apply']
    exact ha.maps hx
  obtain ⟨n, hn⟩ := hk.elim_directed_cover U (fun _ => isOpen_interior) hsub
    hmono.directed_le
  refine ⟨n + 1, fun x hx => ?_⟩
  rw [iterate_succ_apply]
  exact (interior_subset (s := F^[n] ⁻¹' ball o r)) (hn (hm hx))

end HolomorphicOverlaps
