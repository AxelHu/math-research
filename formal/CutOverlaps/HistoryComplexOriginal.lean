import CutOverlaps.HistoryComplexPlane
import CutOverlaps.HistoryComplexStrict
import CutOverlaps.HistoryComplexRoots
import CutOverlaps.HistoryComplexPowers

/-! From the original open-domain hypotheses to the planar
conditional formula on arbitrarily long equal-length blocks.
The word alphabet, coordinates and core need no process input.
Only the subcritical entropy experiment remains a hypothesis. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts (Word Process)
open Components Geometric Angles HolomorphicOverlaps
open TestGeometry (product)

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A} {L n : ℕ}

theorem open_plane [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (family : OpenFamily Δ φ) (nr : ¬ AllReal Δ φ) (nonlinear : ¬ AffineIn Δ φ) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ Δ ∧
      (∀ i, closure (φ i '' Δ) ⊆ interior K) ∧
      ∀ᶠ n : ℕ in atTop, ∃ L, 0 < L ∧ n ≤ L ∧ L ≤ n+1 ∧
        ¬ AllReal Δ (product φ : Word A L → ℂ → ℂ) ∧
        ¬ AffineIn Δ (product φ : Word A L → ℂ → ℂ) ∧
        ∃ r : Realized (product φ : Word A L → ℂ → ℂ) K Bool,
          r.core = K ∧ r.outer ⊆ Δ ∧ r.Closing ∧
          ∀ p : Process (Word A L), p.Positive →
            (r.observation.ratio p < 2 → FiniteAngles p r.observation polar) →
            r.Formula p 2 := by
  obtain ⟨K,compact,conn,sub,hull,contract⟩ := contracting_blocks family
  refine ⟨K,compact,conn,sub,hull,?_⟩
  obtain ⟨N,valid⟩ := eventually_atTop.1 contract
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with n np nN
  obtain ⟨L,lo,hi,nonreal⟩ := blocked_nonreal family nr n
  have pos := np.trans_le lo
  have na : ¬ AffineIn Δ (product φ : Word A L → ℂ → ℂ) :=
    fun h => nonlinear (blocked_affine family pos h)
  have good := valid L (nN.trans lo)
  exact ⟨L,pos,lo,hi,nonreal,na,
    plane (blocked_family family pos) nonreal na compact conn.nonempty conn.isPreconnected sub
      (fun i => (good i).1) (fun i => (good i).2.1) (fun i => (good i).2.2)⟩

end CutOverlaps.History
