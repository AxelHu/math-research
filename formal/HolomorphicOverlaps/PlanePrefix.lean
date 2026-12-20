import HolomorphicOverlaps.PlaneAttract

/-!
# A compact set containing every primitive prefix

The inverse of an original generator is evaluated only on its image
of the domain. The argument uses continuous dependence on the starting
point there. It does not require that inverse letters preserve a tube.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {D K : Set ℂ} {φ : ι → ℂ → ℂ} {x y : ℂ}

lemma directed_analytic {a : Bool × ι} {s : List (Bool × ι)}
    (h : Walk D φ (a :: s) x y) (ho : IsOpen D)
    (hφ : ∀ i, Regular D (φ i)) (hi : ∀ i, InjOn (φ i) D) :
    AnalyticAt ℂ (directed D φ a) x := by
  rcases a with ⟨v, i⟩
  cases v
  · exact (hφ i).inverse ho (hi i) _ (h.2.1 rfl)
  exact (hφ i).analytic x h.start

def PrefixBound (D : Set ℂ) (φ : ι → ℂ → ℂ) (s : List (Bool × ι)) (K M : Set ℂ) : Prop :=
  ∀ u v, s = u ++ v → MapsTo (word (directed D φ) u) K M

theorem compact_bound (ho : IsOpen D) (hφ : ∀ i, Regular D (φ i))
    (hi : ∀ i, InjOn (φ i) D) (s : List (Bool × ι)) (hc : IsCompact K)
    (hw : ∀ x ∈ K, ∃ y, Walk D φ s x y) :
    ∃ M, IsCompact M ∧ M ⊆ D ∧ PrefixBound D φ s K M := by
  induction s generalizing K with
  | nil =>
    refine ⟨K, hc, fun x hx => (hw x hx).choose_spec.start, ?_⟩
    intro u v he
    have hu := (List.append_eq_nil_iff.mp he.symm).1
    subst u
    exact mapsTo_id K
  | cons a s ih =>
    have ha : ContinuousOn (directed D φ a) K := by
      intro x hx
      exact (directed_analytic (hw x hx).choose_spec ho hφ hi).continuousAt.continuousWithinAt
    obtain ⟨M, hm, hd, hp⟩ := ih (hc.image_of_continuousOn ha) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := hw x hx
      exact ⟨y, hy.2.2⟩)
    refine ⟨K ∪ M, hc.union hm, union_subset (fun x hx => (hw x hx).choose_spec.start) hd, ?_⟩
    intro u v he x hx
    cases u with
    | nil => exact Or.inl hx
    | cons b u =>
      obtain ⟨rfl, he'⟩ := List.cons.inj he
      exact Or.inr (hp u v he' (mem_image_of_mem _ hx))

open Packet

variable {Ω L : Set ℂ} {δ : ℝ} {m : ℕ} {w : List (Packet ι)}

lemma Packet.valid.prefix (h : valid Ω φ L δ m w) {u v : List (Packet ι)} (he : w = u ++ v) :
    valid Ω φ L δ m u := by
  intro a ha
  exact h a (he.symm ▸ List.mem_append_left v ha)

lemma Packet.domain_prefix {u v : List (Packet ι)} (he : w = u ++ v) (hx : x ∈ domain D w) :
    x ∈ domain D u := by
  intro a b hab
  apply hx a (b ++ steps v)
  rw [he, steps, List.map_append, ← List.append_assoc]
  exact congrArg (fun t => t ++ steps v) hab

end HolomorphicOverlaps
