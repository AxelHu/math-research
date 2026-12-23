import CutOverlaps.PlaceSelectShieldDeck

/-! Conditions on a revealed slot which certify a marked step.
Each half of the comparison uses its own strict half of the data. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

namespace Context
variable {r : Context φ I}
namespace Reserve
variable (a : r.Reserve) {X J : Type} [LinearOrder J] (e : X ≃ (J → a.S.A))
    {m k : ℕ}

def inserted (j : J) (p : X → List A) (i : X) :=
  p i ++ a.S.letter (e i j)

local notation "run" => RealMultipliers.word φ

structure Hit (E : X → Prop) (j : J) (m k : ℕ) (p q u v : X → List A) : Prop where
  large : 0 < k
  same : ∀ i, (p i).length = (q i).length
  cap : ∀ i, (a.inserted e j q i).length ≤ m
  tail : ∀ i, (u i).length ≤ m
  past : ∀ i i', (∀ t < j, e i t = e i' t) → p i = p i' ∧ q i = q i'
  future : ∀ i i', (∀ t > j, e i t = e i' t) → u i = u i' ∧ v i = v i'
  close : ∀ i, ∀ x ∈ I, dist (run (p i) x) (run (q i) x) ≤ period (a.fees.need m)
  final : ∀ i, E i → ∀ x ∈ I,
    dist (run (a.inserted e j p i) (run (u i) x))
      (run (a.inserted e j q i) (run (v i) x)) ≤
        period (a.fees.terminal m (a.M*k))
  big : ∀ i, E i → ∃ x ∈ I, period k <
    dist (run (a.inserted e j p i) x) (run (a.inserted e j q i) x)

omit [Fintype A] in
theorem marked {E : X → Prop} {j : J} {p q u v : X → List A}
    (h : a.Hit e E j m k p q u v) :
    ∃ P Q, Marked e r.Ω I (fun x => RealMultipliers.word φ (a.S.letter x)) a.δ a.M E j P Q k := by
  have same (i) : (a.inserted e j p i).length = (a.inserted e j q i).length :=
    by simp only [inserted,List.length_append,h.same]
  have short (i) : (p i).length ≤ m :=
    by
      have hh := h.cap i
      rw [inserted,List.length_append,←h.same] at hh
      omega
  choose P pre using fun i => a.fees.solve (h.same i) (short i) (h.close i)
  choose Q post using fun i => a.fees.solve (same i) ((same i).le.trans (h.cap i))
    (fun x hx => by
      rw [inserted,inserted,RealMultipliers.word_append,RealMultipliers.word_append]
      exact h.close i _ (r.keep _ hx))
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
    exact (pre i).step (post i) hz
  exact fun i hi => (post i).moves (h.big i hi)

end Reserve
end Context

end CutOverlaps.History.Sets.Shield
