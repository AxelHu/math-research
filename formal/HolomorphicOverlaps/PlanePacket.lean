import HolomorphicOverlaps.PlaneGuard

/-!
# Both orientations with common positive-word length

The ambient hypotheses are obtained directly from the two analytic
profiles. Only self-mapping and injectivity are used for the walks.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

structure Stage {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ) : Prop where
  ambient : IsOpen Ω
  inner : IsOpen D
  guard : D ⊆ L
  compact : IsCompact L
  outer : L ⊆ Ω
  generators : ∀ i, MapsTo (φ i) Ω Ω
  injective : ∀ i, InjOn (φ i) Ω
  invariant : ∀ i, MapsTo (φ i) D D
  available : ∀ a b c, Available Ω φ (quadratic a b c)

theorem Chart.stage {ι : Type*} {Ω O D L : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ : ℂ}
    {p q : ℕ → List ι} {P Q : MapSeq} {d δ : ℕ → ℂ} {R : ℝ}
    (h : Chart Ω φ f μ) (hi : ∀ i, InjOn (φ i) Ω) (hs : Profiles O P Q d δ)
    (hr : 0 < R) (hk : closedBall 0 (2 * R) ⊆ O) (hΩ : Ω ⊆ closedBall 0 (R / 2))
    (hl : ∀ j, (p j).length = (q j).length)
    (hp : ∀ᶠ j in atTop, EqOn (P j) (word φ (p j)) Ω ∧ EqOn (Q j) (word φ (q j)) Ω)
    (hd : IsOpen D) (hdL : D ⊆ L) (hc : IsCompact L) (hL : L ⊆ Ω)
    (hm : ∀ i, MapsTo (φ i) D D) : Stage Ω φ D L :=
  ⟨h.domain, hd, hdL, hc, hL, fun i => (h.letters i).maps, hi, hm,
    h.complex_quadratic hi (hs.motion hr hk h.domain hΩ hl hp)⟩

structure Packet (ι : Type*) where
  act : ℂ → ℂ
  undo : ℂ → ℂ
  den : List ι
  num : List ι

namespace Packet

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ : ℝ} {m : ℕ}

def flip (a : Packet ι) : Packet ι := ⟨a.undo, a.act, a.num, a.den⟩

def turn (w : List (Packet ι)) : List (Packet ι) := w.reverse.map flip

def steps (w : List (Packet ι)) := w.map act

def code (w : List (Packet ι)) := w.flatMap fun a => expanded a.den a.num

def valid (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (L : Set ℂ) (δ : ℝ) (m : ℕ)
    (w : List (Packet ι)) : Prop :=
  ∀ a ∈ w, Padded Ω φ L δ m a.act a.den a.num a.undo

lemma flip_flip (a : Packet ι) : a.flip.flip = a := rfl

lemma turn_turn (w : List (Packet ι)) : turn (turn w) = w := by
  rw [turn, turn, ← List.map_reverse, List.reverse_reverse, List.map_map]
  simp only [show flip (ι := ι) ∘ flip = id from rfl, List.map_id]

lemma turn_cons (a : Packet ι) (w : List (Packet ι)) :
    turn (a :: w) = turn w ++ [a.flip] := by
  simp [turn]

variable {w : List (Packet ι)}

lemma valid.tail {a : Packet ι} (h : valid Ω φ L δ m (a :: w)) : valid Ω φ L δ m w :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

lemma valid.turned (h : valid Ω φ L δ m w) : valid Ω φ L δ m (turn w) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hp := h b (List.mem_reverse.mp hb)
  exact ⟨hp.numerator, hp.denominator, hp.reverse, hp.analytic, hp.injectiveRev,
    hp.injective, hp.right, hp.left, hp.smallRev, hp.small, hp.identityRev, hp.identity,
    hp.walkRev, hp.walk⟩

lemma valid.small (h : valid Ω φ L δ m w) : SmallList Ω φ L δ (steps w) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hp := h b hb
  exact ⟨b.den, b.num, b.undo, hp.denominator.trans hp.numerator.symm, hp.analytic, hp.reverse,
    fun _ hz => (hp.walk _ hz).endpoint.2, fun _ hz => (hp.walkRev _ hz).endpoint.2,
    hp.left, hp.right, hp.identity, hp.identityRev, hp.small, hp.smallRev⟩

theorem package {v : List (ℂ → ℂ)} (hv : SmallList Ω φ L δ v)
    (ctx : Stage Ω φ D L) (i : ι) :
    ∀ᶠ n : ℕ in atTop, ∃ w : List (Packet ι), valid Ω φ L δ n w ∧ steps w = v := by
  filter_upwards [pad_all hv ctx.outer ctx.generators ctx.injective i] with n hn
  obtain ⟨c, hc⟩ := Encoding.choose_encoding hn
  let pack (a : ℂ → ℂ) : Packet ι := ⟨a, c.back a, c.den a, c.num a⟩
  refine ⟨v.map pack, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hc b hb
  rw [steps, List.map_map, show act ∘ pack = id from rfl, List.map_id]

end Packet
end HolomorphicOverlaps
