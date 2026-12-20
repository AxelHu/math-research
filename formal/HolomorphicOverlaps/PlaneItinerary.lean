import HolomorphicOverlaps.PlanePacket

/-!
# Exact inverse trajectories on the full set of permissible inputs
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ : ℝ} {m : ℕ}
variable {w : List (Packet ι)} {x : ℂ}

def eval (w : List (Packet ι)) := run (steps w)

def domain (D : Set ℂ) (w : List (Packet ι)) : Set ℂ := {x | Keeps D (steps w) x}

lemma steps_turn_cons (a : Packet ι) (w : List (Packet ι)) :
    steps (turn (a :: w)) = steps (turn w) ++ [a.undo] := by
  rw [turn_cons, steps, List.map_append]
  rfl

lemma valid.itinerary (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (hx : x ∈ domain D w) :
    eval w x ∈ domain D (turn w) ∧ eval (turn w) (eval w x) = x ∧
      Walk D φ (code w) x (eval w x) := by
  change Keeps D (steps w) x at hx
  induction w generalizing x with
  | nil => exact ⟨hx, rfl, hx.start, rfl⟩
  | cons a w ih =>
    change Keeps D (a.act :: steps w) x at hx
    have ha := h a List.mem_cons_self
    have mx := ctx.guard hx.start
    have hy := hx.tail.start
    obtain ⟨hg, hr, hw⟩ := ih h.tail hx.tail
    have hback : Keeps D [a.undo] (a.act x) :=
      Keeps.head hy (Keeps.empty (by rw [ha.left mx]; exact hx.start))
    refine ⟨?_, ?_, ?_⟩
    · change Keeps D (steps (turn (a :: w))) (eval w (a.act x))
      rw [steps_turn_cons]
      apply Keeps.append hg
      change Keeps D [a.undo] (eval (turn w) (eval w (a.act x)))
      rwa [hr]
    · change run (steps (turn (a :: w))) (eval w (a.act x)) = x
      rw [steps_turn_cons, run_concat, Function.comp_apply]
      change a.undo (eval (turn w) (eval w (a.act x))) = x
      rw [hr, ha.left mx]
    exact (walk_ratio ctx.invariant (fun i => (ctx.injective i).mono (ctx.guard.trans ctx.outer)) hx.start hy
      (ha.identity x mx)).append hw

lemma valid.inverse (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L) :
    LeftInvOn (eval (turn w)) (eval w) (domain D w) :=
  fun _ hx => (h.itinerary ctx hx).2.1

lemma valid.image_domain (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L) :
    eval w '' domain D w = domain D (turn w) := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hx => (h.itinerary ctx hx).1) ?_
  intro y hy
  obtain ⟨hm, he, _⟩ := h.turned.itinerary ctx hy
  rw [turn_turn] at hm he
  exact ⟨eval (turn w) y, hm, he⟩

lemma valid.univalent (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L) :
    InjOn (eval w) (domain D w) := (h.inverse ctx).injOn

lemma valid.analytic (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L) :
    AnalyticOnNhd ℂ (eval w) (domain D w) :=
  fun _ hx => (h.small.local_run ctx.inner ctx.guard hx).1

lemma valid.open_domain (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L) :
    IsOpen (domain D w) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => (h.small.local_run ctx.inner ctx.guard hx).2

lemma valid.product (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (hx : x ∈ domain D w) :
    deriv (eval (turn w)) (eval w x) * deriv (eval w) x = 1 := by
  have hm := (h.itinerary ctx hx).1
  have hh := (h.turned.analytic ctx _ hm).differentiableAt.hasDerivAt.comp x
    (h.analytic ctx x hx).differentiableAt.hasDerivAt
  have he : eval (turn w) ∘ eval w =ᶠ[𝓝 x] id := by
    filter_upwards [(h.open_domain ctx).mem_nhds hx] with z hz
    exact h.inverse ctx hz
  exact hh.deriv.symm.trans (he.deriv_eq.trans (deriv_id _))

lemma valid.noncritical (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (hx : x ∈ domain D w) : deriv (eval w) x ≠ 0 := by
  intro he
  have hp := h.product ctx hx
  rw [he, mul_zero] at hp
  exact zero_ne_one hp

end HolomorphicOverlaps.Packet
