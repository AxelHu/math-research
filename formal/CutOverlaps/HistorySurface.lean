import CutOverlaps.HistoryZoom

/-! The padding and itinerary facts of PlanePacket and PlaneItinerary
need only the geometric fields of Stage. Here they are proved with
those fields only, so they also apply to real-symmetric systems. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.Packet
namespace Surface

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ : ℝ} {m : ℕ}
    {w : List (Packet ι)} {x : ℂ} (ctx : Surface Ω φ D L)
include ctx

theorem package {v : List (ℂ → ℂ)} (hv : SmallList Ω φ L δ v)
    (i : ι) :
    ∀ᶠ n : ℕ in atTop, ∃ w : List (Packet ι), valid Ω φ L δ n w ∧ Packet.steps w = v := by
  filter_upwards [pad_all hv ctx.outer ctx.generators ctx.injective i] with n hn
  obtain ⟨c, hc⟩ := Encoding.choose_encoding hn
  let pack (a : ℂ → ℂ) : Packet ι := ⟨a, c.back a, c.den a, c.num a⟩
  refine ⟨v.map pack, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hc b hb
  rw [Packet.steps, List.map_map, show act ∘ pack = id from rfl, List.map_id]

lemma itinerary (h : valid Ω φ L δ m w)
    (hx : x ∈ domain D w) :
    eval w x ∈ domain D (turn w) ∧ eval (turn w) (eval w x) = x ∧
      Walk D φ (code w) x (eval w x) := by
  change Keeps D (Packet.steps w) x at hx
  induction w generalizing x with
  | nil => exact ⟨hx, rfl, hx.start, rfl⟩
  | cons a w ih =>
    change Keeps D (a.act :: Packet.steps w) x at hx
    have ha := h a List.mem_cons_self
    have mx := ctx.guard hx.start
    have hy := hx.tail.start
    obtain ⟨hg, hr, hw⟩ := ih h.tail hx.tail
    have hback : Keeps D [a.undo] (a.act x) :=
      Keeps.head hy (Keeps.empty (by rw [ha.left mx]; exact hx.start))
    refine ⟨?_, ?_, ?_⟩
    · change Keeps D (Packet.steps (turn (a :: w))) (eval w (a.act x))
      rw [steps_turn_cons]
      apply Keeps.append hg
      change Keeps D [a.undo] (eval (turn w) (eval w (a.act x)))
      rwa [hr]
    · change run (Packet.steps (turn (a :: w))) (eval w (a.act x)) = x
      rw [steps_turn_cons, run_concat, Function.comp_apply]
      change a.undo (eval (turn w) (eval w (a.act x))) = x
      rw [hr, ha.left mx]
    exact (walk_ratio ctx.invariant (fun i => (ctx.injective i).mono (ctx.guard.trans ctx.outer)) hx.start hy
      (ha.identity x mx)).append hw

lemma inverse (h : valid Ω φ L δ m w) :
    LeftInvOn (eval (turn w)) (eval w) (domain D w) :=
  fun _ hx => (ctx.itinerary h hx).2.1

lemma univalent (h : valid Ω φ L δ m w) :
    InjOn (eval w) (domain D w) := (ctx.inverse h).injOn

lemma analytic (h : valid Ω φ L δ m w) :
    AnalyticOnNhd ℂ (eval w) (domain D w) :=
  fun _ hx => (h.small.local_run ctx.inner ctx.guard hx).1

lemma open_domain (h : valid Ω φ L δ m w) :
    IsOpen (domain D w) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => (h.small.local_run ctx.inner ctx.guard hx).2

lemma product (h : valid Ω φ L δ m w)
    (hx : x ∈ domain D w) :
    deriv (eval (turn w)) (eval w x) * deriv (eval w) x = 1 := by
  have hm := (ctx.itinerary h hx).1
  have hh := (ctx.analytic h.turned _ hm).differentiableAt.hasDerivAt.comp x
    (ctx.analytic h x hx).differentiableAt.hasDerivAt
  have he : eval (turn w) ∘ eval w =ᶠ[𝓝 x] id := by
    filter_upwards [(ctx.open_domain h).mem_nhds hx] with z hz
    exact ctx.inverse h hz
  exact hh.deriv.symm.trans (he.deriv_eq.trans (deriv_id _))

lemma noncritical (h : valid Ω φ L δ m w)
    (hx : x ∈ domain D w) : deriv (eval w) x ≠ 0 := by
  intro he
  have hp := ctx.product h hx
  rw [he, mul_zero] at hp
  exact zero_ne_one hp

end Surface
end CutOverlaps.History
