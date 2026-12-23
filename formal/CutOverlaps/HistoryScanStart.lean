import CutOverlaps.HistoryScanResidue

/-! Screen the row at its central level. The same price
controls both directions, with no separate center scale. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {J v : ℕ} {θ : ℝ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (band : Typical q φ I l v n θ)

include cap in
theorem Typical.starting {e : ℝ} {N : ℕ}
    (reg : Typical q φ I (k+m) v n θ)
    (balanced : pointPrice q p (v+N) ≤ pointPrice q p v + pointPrice q p N + e) (t : ℕ) :
    entropy q.paths univ (start q φ k m v) (blank _) ≤
      pointPrice q p v + fee J (k+m) v n θ + m * Dictionary.price q.ν id ∧
    cmi q.paths (CutOverlaps.words q.R (k+m))
      ((q.location p (v+N)).pair (Grid.moved (CutOverlaps.words q.R t) (k+m)))
      (start q φ k m v) ≤
      e + fee J (k+m) N n θ + fee J (k+m) v n θ + t * Dictionary.price q.ν id := by
  have unread := reg.unread p cap N
  obtain ⟨d,T,loss,le,_,B,rare⟩ := reg
  have eq : v = v-d+d := (Nat.sub_add_cancel (by omega)).symm
  have price : ((J:ℝ)+d+4)*2 + (1+q.paths.real Tᶜ*((J:ℝ)+v+2)*2) ≤
      fee J (k+m) v n θ := by
    have small : 0 ≤ θ := measureReal_nonneg.trans rare
    unfold fee
    gcongr
    norm_num
  constructor
  · exact (Shared.pair q.paths _ _ _).trans (add_le_add
      ((Shared.joint q.paths _ (q.location p v)).trans
        (add_le_add le_rfl ((B.center_cost p cap eq).trans price))) (prefix_price k m).le)
  refine (clock_cost p _ _ _ _).trans (add_le_add ?_ le_rfl)
  refine (residue p (start_known q φ k m v) balanced unread).trans (add_le_add le_rfl ?_)
  exact (B.measured p cap eq (start q φ k m v) (fun _ _ h => address_near q φ h.1)).trans price


end CutOverlaps.History.Sets.Scan
