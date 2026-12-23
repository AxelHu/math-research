import CutOverlaps.PacketGainTraceReserve

/-! A local certificate at one selected slot. It uses only
factorizations in the original product monoid. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable {r : Atlas G}
namespace Reserve
variable (a : r.Reserve) {I J : Type} [LinearOrder J] (e : I ≃ (J → a.S.A))
    {m k : ℕ}

def inserted (j : J) (p : I → Piece G) (i : I) :=
  (p i).join (a.S.letter (e i j))

structure Hit (E : I → Prop) (j : J) (m k : ℕ) (p q u v : I → Piece G) : Prop where
  large : 0 < k
  same : ∀ i, (p i).length = (q i).length
  cap : ∀ i, (a.inserted e j q i).length ≤ m
  tail : ∀ i, (u i).length ≤ m
  past : ∀ i i', (∀ t < j, e i t = e i' t) → p i = p i' ∧ q i = q i'
  future : ∀ i i', (∀ t > j, e i t = e i' t) → u i = u i' ∧ v i = v i'
  close : ∀ i, ∀ x : unitInterval, dist ((p i).act x) ((q i).act x) ≤ period (a.fees.need m)
  final : ∀ i, E i → ∀ x : unitInterval,
    dist ((a.inserted e j p i).act ((u i).act x))
      ((a.inserted e j q i).act ((v i).act x)) ≤
        period (a.fees.terminal m (a.M*k))
  big : ∀ i, E i → ∃ x : unitInterval, period k <
    dist ((a.inserted e j p i).act x) ((a.inserted e j q i).act x)

theorem marked {E : I → Prop} {j : J} {p q u v : I → Piece G}
    (h : a.Hit e E j m k p q u v) :
    ∃ P Q, Marked e r.Ω (Lift.line unitInterval) a.B a.δ a.M E j P Q k := by
  have same (i) : (a.inserted e j p i).length = (a.inserted e j q i).length :=
    congrArg (· + a.S.length) (h.same i)
  have short (i) : (p i).length ≤ m :=
    (h.same i).le.trans ((Nat.le_add_right _ _).trans (h.cap i))
  choose P pre using fun i => a.fees.solve (h.same i) (short i) (h.close i)
  choose Q post using fun i => a.fees.solve (same i) ((same i).le.trans (h.cap i))
    (fun x => h.close i ((a.S.letter (e i j)).act x))
  refine ⟨P,Q,h.large,?_,?_,?_,?_,?_,?_⟩
  · exact fun i _ z hz => ((pre i).near _ (r.domain.sub hz)).trans a.fees.small
  · exact fun i _ z hz => ((post i).near _ (r.domain.sub hz)).trans a.fees.small
  · intro i _ l _ eq z hz
    obtain ⟨e₁,e₂⟩ := h.past l i eq
    have b := pre l
    rw [e₁,e₂] at b
    exact b.unique (pre i) hz
  · intro i hi l hl eq z hz
    obtain ⟨e₁,e₂⟩ := h.future l i eq
    have fin := h.final l hl
    rw [e₁,e₂] at fin
    rw [←tolerance_nat]
    exact (post l).recovered (post i) (h.cap l) (h.cap i) (h.tail i)
      (Nat.mul_pos a.hp h.large) fin (h.final i hi) z hz
  · intro i _ z hz
    rw [a.spells _ (r.domain.sub hz),a.spells _ ((post i).delta hz)]
    exact (pre i).step (post i) hz
  exact fun i hi => (post i).moves (h.big i hi)

end Reserve
end Atlas
end DistinctPressure.PacketGain.Guarding
