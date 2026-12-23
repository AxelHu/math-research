import CutOverlaps.PacketGainRecord

/-! The packet family may change its alphabet and its law after
every reuse. Its two numerical invariants are always computed on
the independent record process. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

structure Source (K : Set unitInterval) where
  A : Type
  [space : MeasurableSpace A]
  [atoms : MeasurableSingletonClass A]
  [finite : Fintype A]
  [live : Nonempty A]
  ν : Measure A
  [prob : IsProbabilityMeasure ν]
  f : A → ℝ → ℝ
  sys : Interval f
  forward : ∀ a, MapsTo (f a) (ambient K) (ambient K)
  slots : ℕ
  pos : 0 < slots

attribute [instance] Source.space Source.atoms Source.finite Source.live Source.prob

namespace Source

variable {K : Set unitInterval} (q : Source K)

def model : Realized q.f Line.segment Unit :=
  Classical.choose (Realized.unit_interval q.sys.forward q.sys.analytic q.sys.slope)

abbrev data := packet q.ν q.model q.slots q.pos
abbrev paths := independent q.ν
abbrev curve := partialInfo q.ν q.model
abbrev atScale := observed q.model

theorem below (compact : IsCompact K) (live : K.Nonempty) :
    q.data.information ≤ (dimH K).toReal * q.data.lyapunov :=
  packet_bound q.ν q.model q.slots q.pos q.sys compact live q.forward

theorem curve_mono : Monotone q.curve := partial_mono q.ν q.model

theorem curve_le (t : ℝ) : q.curve t ≤ q.data.information := partial_le q.ν q.model t

theorem atScale_refines {t u : ℝ} (h : t ≤ u) : (q.atScale u).refines (q.atScale t) :=
  location_refines q.model (Nat.floor_mono (Scale.resolution_mono h))

end Source
end DistinctPressure.PacketGain
