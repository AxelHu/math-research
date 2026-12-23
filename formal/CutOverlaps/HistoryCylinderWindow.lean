import CutOverlaps.HistoryCylinderLogged
import CutOverlaps.HistoryRoutePacket

/-! A deterministic interface for a row of arbitrary length.
The marked segment length bound and its label resolution are
chosen before the markers. Only the final report depends on H. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {x y : ℝ} {U V : Piece G}
variable {s d D m n b : ℕ} {i : σ} {h : MarkerChart seg} {z c r L : ℝ}
    {k : ℕ → ℕ} {C : Fin s → MarkerChart seg} {B : Fin s → Piece G}

variable {X J : Type}

def stable (a : Piece G) (W : X → Piece G) (R : X → J) (N : ℕ) : Prop :=
  ∀ x y, (∀ z : unitInterval,
    dist (((W x).join a).act z) (((W y).join a).act z) ≤ period N) → R x = R y

structure Window (a : Piece G) (B : Fin s → Piece G) (m b E H F : ℕ) where
  edge : ℕ → Piece G → Piece G → Prop
  tag : Fin s → Piece G → Stamp m
  loop : ∀ j W, edge j W W
  decoder : ∀ {X J : Type} (W : X → Piece G) (R : X → J),
    (∀ x, ((W x).join a).length ≤ b*m) → stable a W R (E*m) →
    Route.Endpoints (fun j x y => edge j (W x) (W y)) R s
  recover : ∀ N ≥ m, ∀ j : Fin s, ∀ A A' U V S : Piece G,
    (U.join a).length ≤ b*m → (V.join a).length ≤ b*m →
    ((encoded A' a (B j) V).join S).length ≤ H*N →
    precise ((encoded A a (B j) U).join S) ((encoded A' a (B j) V).join S) (F*N) →
    tag j U = tag j V → edge j U V

def relation (C : Fin s → MarkerChart seg) (d D : ℕ) (r w ε : ℝ) (a : Piece G)
    (k : ℕ) (U V : Piece G) : Prop :=
  ∀ j : Fin s, j.val = k → Recovery.Link (C j) d D r w ε (input U a) (input V a)

theorem decoding {E M : ℕ} {L : ℝ}
    (widths : ∀ N, ∀ U : Piece G, U.length ≤ b*N → period (M*N) ≤ |gap (line U)|)
    (det : Recovery.Detects C d n L) (le : d ≤ D) (scale : E ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m : ℕ in atTop, ∀ (a : Piece G)
      (X J : Type) (W : X → Piece G) (R : X → J),
      (∀ x, ((W x).join a).length ≤ b*m) → stable a W R (E*m) →
      Route.Endpoints (fun j x y => relation C d D r (period ((M+1)*m))
        (period (Recovery.fine n M*m)) a j (W x) (W y)) R s := by
  obtain ⟨r,p,ok⟩ := Recovery.decoder det le M
  refine ⟨r,p,?_⟩
  filter_upwards [ok] with m hm
  intro a X J W R len label
  refine hm X J (fun x => input (W x) a) R _ (fun _ => line_maps _)
    (fun x => width (continuous _) (widths m _ (len x))) ?_
    (fun j _ _ h => h j rfl)
  intro x y close
  apply label
  intro z
  have h := close z z.property
  dsimp only [input] at h
  rw [line_apply _ z.property,line_apply _ z.property,←Real.dist_eq] at h
  exact h.trans (Jet.anti (Nat.mul_le_mul_right _ scale))

end CutOverlaps.History.Cylinder
