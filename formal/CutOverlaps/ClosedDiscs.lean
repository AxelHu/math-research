import CutOverlaps.ThinFamily

/-! The center need not belong to the compact domain. The event
is a set of actual words, tested on the whole image of the domain. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Components

universe v
variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {J : Type v} {r : ℝ} {incl : X → Y}

def obstacle (incl : X → Y) (r : ℝ) (y : Y) := {x : X | dist (incl x) y ≤ 2*r}

theorem small_obstacle (iso : Isometry incl) (y : Y) :
    Thin (obstacle incl r y) (4*r) := by
  intro x hx z hz
  change dist (incl x) y ≤ 2*r at hx
  change dist (incl z) y ≤ 2*r at hz
  rw [←iso.dist_eq x z]
  linarith only [hx,hz,dist_triangle_right (incl x) (incl z) y]

variable [Nonempty A] {f : A → Action X} {m : ℕ}

def safe (f : A → Action X) (incl : X → Y) (m : ℕ) (r : ℝ) (centers : J → Y) :=
  {u : Word A m | ∀ j x, 2*r < dist (incl ((point f m u).map x)) (centers j)}

theorem word_event (centers : J → Y) :
    (block 0 m ⁻¹' safe f incl m r centers) =
      ⋂ j, outside f m (obstacle incl r (centers j)) := by
  ext w
  rw [mem_iInter]
  change (∀ j x, 2*r < dist (incl ((point f m (block 0 m w)).map x)) (centers j)) ↔ _
  rw [point_eq]
  exact forall_congr' fun j => forall_congr' fun _ => not_le.symm

variable [MeasurableSpace A] {p : Process A} {d η : ℝ} {C R : ℕ}

theorem Scale.discs (h : Scale.{v} p f d η C R)
    {N : ℕ} (hn : 0 < N) [Fintype J] (size : (Fintype.card J:ℝ) ≤ d^N)
    (iso : Isometry incl) (centers : J → Y) (long : R*N ≤ m) :
    p.law.real (block 0 m ⁻¹' safe f incl m (tolerance ((C*N:ℕ):ℝ)) centers)ᶜ ≤ η := by
  rw [word_event]
  exact h N hn J size _ (fun j => small_obstacle iso (centers j)) m long

end CutOverlaps.Avoid
