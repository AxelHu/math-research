import CutOverlaps.FramePacket

/-! The local budget on the original reference process. The same
history determines all tested old indices. The partial-sum reading
at the final scale is taken under the actual product law. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open Transfer MeasureTheory Cells Packet
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (t : ℕ) (x : Samples p) (S : Finset (Fin m))

def partialValue (y : Samples p) := partialSum p (w.field p y) S y

def endCharge (n : ℕ) :=
  localH (Narrow.copies p) (w.history p θ t) (w.partialValue p S) (t+n) x

theorem match_end (n : ℕ) :
    Packet.terminal p w.mark (w.field p x) θ t x S n = w.endCharge p θ t x S n := by
  change observedPrice p ((panel p w.mark (w.field p x) θ t).atPoint x)
      (partialSum p (w.field p x) S) (t+n) =
    observedPrice p ((w.history p θ t).atPoint x) (w.partialValue p S) (t+n)
  rw [←w.literal_history]
  unfold observedPrice
  congr 1
  funext a
  have h := Kernel.supported _ _ (w.history_live p θ t x) a
  have eq := w.same p θ h
  have hfield : w.field p ((Kernel.sample (Narrow.copies p)
      ((w.history p θ t).atPoint x)).value a) = w.field p x := by
    unfold field
    rw [eq]
  rw [partialValue,hfield]

def holds (q k b : ℕ) :=
  ∀ i < q, ∀ j, w.active p (t+i*k+b) j x ↔ j ∈ S

def currentRows := actual p w.mark (w.field p x) θ t x

theorem window [Nonempty K] (j : Fin m) (v : Space K)
    {q r b k : ℕ} {δ η : ℝ} {e : ℕ → Fin (w.currentRows p θ t x j).size → ℝ}
    (hj : j ∉ S) (hm : w.holds p t x S q k b)
    (hc : tests p w.mark (w.field p x) θ t x j v q k δ e)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 0 < r)
    (hb : 2 * Fintype.card K * 2^k ≤ 2^b) (l : ℕ) :
    2*δ*k*(∑ i ∈ range q, w.priceChance p θ t x (t+i*k+b) η) ≤
      (q:ℝ) * (2*δ*k*((4:ℝ)^b/(r*η)) + overhead (Fintype.card K)) +
      errors p w.mark (w.field p x) θ t x j q e + 4*Fintype.card K +
      r * (w.endCharge p θ t x (insert j S) (q*k+l) -
        Packet.charge p w.mark (w.field p x) θ t x j v (q*k+l) + 3*Fintype.card K) := by
  have h := Packet.physical p w.mark (w.field p x) θ t x S j v hj hc hδ hη hr hb l
  rw [w.match_end] at h
  have he : (∑ i ∈ range q, Packet.chance p w.mark (w.field p x) θ t x S (t+i*k+b) η) =
      ∑ i ∈ range q, w.priceChance p θ t x (t+i*k+b) η :=
    sum_congr rfl fun i hi => w.match_chance p θ t x S (hm i (mem_range.mp hi)) η
  rwa [he] at h

end CutOverlaps.Dictionary.Frames
