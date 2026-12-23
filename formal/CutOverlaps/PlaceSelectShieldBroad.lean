import CutOverlaps.PlaceSelectShieldCover

/-! Precision transfer before and after an arbitrary common suffix. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts

namespace Context
variable {r : Context φ I}
namespace Fees
variable {δ : ℝ} {a b p : List A} {m k : ℕ} (t : r.Fees δ)

omit [Fintype A]

theorem contrast (len : a.length = b.length) :
    Zeros.Bounded r.V (fun z => RealMultipliers.word φ a z - RealMultipliers.word φ b z)
      ((2:ℝ)^t.b) := by
  have h := Lift.contrast_bound r.system t.diameter a.length (extend a.get) (extend b.get)
  rw [path_word] at h
  have eq : composeMaps φ a.length (extend b.get) = RealMultipliers.word φ b := by
    rw [len,path_word]
  rwa [eq] at h

def amplify (m k : ℕ) := t.C*(t.D*m+1)*k

theorem extend_back (len : a.length = b.length) (hk : 0 < k) (short : p.length ≤ m)
    (close : ∀ x ∈ I, dist (RealMultipliers.word φ a (RealMultipliers.word φ p x))
      (RealMultipliers.word φ b (RealMultipliers.word φ p x)) ≤ period (t.amplify m k)) :
    ∀ x ∈ I, dist (RealMultipliers.word φ a x) (RealMultipliers.word φ b x) ≤ period k := by
  have inside := r.eye.trans (r.domain.sub.trans r.embed)
  intro x hx
  rw [dist_eq_norm]
  refine t.broad (t.D*m) _ hk _ (inside (r.keep p r.zero)) _ (t.contrast len) ?_ _ (inside hx)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := t.cover p short hz
  rw [← dist_eq_norm]
  exact close y hy

theorem complex_close (len : a.length = b.length) (hk : 0 < k)
    (close : ∀ x ∈ I, dist (RealMultipliers.word φ a x) (RealMultipliers.word φ b x)
      ≤ period (t.C*k)) :
    ∀ z ∈ r.U, dist (RealMultipliers.word φ a z) (RealMultipliers.word φ b z) ≤ period k := by
  have origin := r.embed (r.domain.sub (r.eye r.zero))
  intro z hz
  rw [dist_eq_norm]
  refine t.broad 0 k hk 0 origin _ (t.contrast len) ?_ z hz
  intro x hx
  rw [zero_add] at hx
  rw [←dist_eq_norm,Nat.zero_add,mul_one]
  exact close x (t.disk hx)

end Fees
end Context

end CutOverlaps.History.Sets.Shield
