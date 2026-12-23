import CutOverlaps.HistoryScanRows

/-! The complex clock experiment follows from the normal
system. The marker is held fixed when changing the letter
budget or the desired precision. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks
open Clock (totalDepth)
variable [Fintype A] (p : Normal F K D I V i r)
    {b : A} {z : ℂ} (chosen : Frame.Marker φ K b z)
    {N L C : ℕ} {τ : ℝ} {s h : ℕ → ℕ}
    {Z₀ : ℕ → Type} (Q : ℕ → Pack A) (n₀ : ℕ → ℕ)

include p in
theorem marker : ∃ b z, Frame.Marker φ K b z := by
  obtain ⟨g⟩ := Disks.ground p
  exact Frame.choose_marker g

include chosen in
theorem rows (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s atTop atTop)
    (low : ∀ᶠ j in atTop, n₀ j ≤ L*h j) (high : ∀ᶠ j in atTop, h j ≤ n₀ j)
    (prep : ∀ᶠ j in atTop, Prepared (Q j) i b N (n₀ j) (s j) (h j))
    (C : ℕ) (pt : 0 < τ) :
    Rows p Q n₀ (fun j => width (Q j) φ) C τ := by
  obtain ⟨g⟩ := Disks.ground p
  obtain ⟨J,cap⟩ := width_bound p
  let P := g.P*N
  let ρ := speed g/2
  have pr := half_pos (speed_pos g)
  have system : ∀ᶠ j in atTop, Costs (Q j) φ I (distortion g) (2*ρ*n₀ j) (P*n₀ j) := by
    filter_upwards [prep] with j q
    rw [show 2*ρ = speed g by unfold ρ;ring]
    exact costs (Q j) g (fun x => (q.2.1 x).1) (fun x => (q.2.1 x).2)
  obtain ⟨R,η,pη,good⟩ := at_all_scales p (distortion g) P pr
  have freq : ∀ᶠ j in atTop, Frequent (Q j) φ D R (n₀ j) η := by
    filter_upwards [system,pn.eventually good] with j costs sure
    exact sure _ costs
  obtain ⟨M,pm,deep⟩ := Clock.large_multiplier (totalDepth P C) pr
  obtain ⟨U,pu,cheap⟩ := Clock.large_multiplier N (by positivity : 0 < τ/4)
  have slack : (N:ℝ) ≤ τ/4*U := by rw [mul_comm]; linarith only [cheap]
  obtain ⟨d,_,use⟩ := accuracy g (totalDepth P C*(2*U))
  let w := Frame.node r z d
  have loc (j) : w j ∈ I := chosen.location g j
  obtain ⟨B,pB,acc⟩ := use w (Frame.distinct g chosen.2.1 d) loc
  obtain ⟨m,H,e,β,pe,pb,ub,ready⟩ := fixed g chosen d pB pη pn ps low high prep freq
  obtain ⟨a,b₀,width,precise,layers⟩ := tune pB pe pt C (2*d)
  refine rows_all p cap pn pr pt C N P (prep.mono fun _ h => h.2.2) system
    loc pB precise slack pu deep pm width layers pb ub ?_
    (prep.mono fun _ h a => (h.2.1 a).1) ready
  obtain ⟨u,hu⟩ := eventually_atTop.mp acc
  filter_upwards [eventually_ge_atTop u] with y hy
  intro l t ht h
  apply (hu (t*y) (hy.trans (Nat.le_mul_of_pos_left _ ht))).mono
  rw [←Nat.mul_assoc _ t, Nat.mul_assoc (totalDepth P C) (2*U) t]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

end CutOverlaps.History.Sets.Scan
