import CutOverlaps.HistoryDiskStep

/-! Decoder for a single short slot in a row of arbitrary
length. All stamps are attached to that slot alone. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

open Ground
variable {X J : Type} {s : ℕ}

def encoded (a t w u z : List A) := (a ++ (t ++ (w ++ u))) ++ (t ++ z)

def Stable (φ : A → ℂ → ℂ) (I : Set ℂ) (a : List A) (W : X → List A)
    (R : X → J) (N : ℕ) : Prop :=
  ∀ x y, Close φ I (W x ++ a) (W y ++ a) (period N) → R x = R y

structure Window (φ : A → ℂ → ℂ) (I : Set ℂ) (a : List A)
    (B : Fin s → List A) (m b E H U : ℕ) where
  edge : ℕ → List A → List A → Prop
  tag : Fin s → List A → Stamp m
  loop : ∀ j W, edge j W W
  decoder : ∀ {X J : Type} (W : X → List A) (R : X → J),
    (∀ x, (W x ++ a).length ≤ b*m) → Stable φ I a W R (E*m) →
    Route.Endpoints (fun j x y => edge j (W x) (W y)) R s
  recover : ∀ N ≥ m, ∀ j : Fin s, ∀ P P' U₀ V₀ S : List A,
    (U₀ ++ a).length ≤ b*m → (V₀ ++ a).length ≤ b*m →
    (encoded P' a (B j) V₀ S).length ≤ H*N →
    Close φ I (encoded P a (B j) U₀ S) (encoded P' a (B j) V₀ S) (period (U*N)) →
    tag j U₀ = tag j V₀ → edge j U₀ V₀

namespace Ground
variable (p : Ground F K D I V i q)
include p

def relation (p : Ground F K D I V i q) (a : List A) (B : Fin s → List A)
    (d L : ℕ) (ρ h t : ℝ) (k : ℕ) (u v : List A) : Prop :=
  ∀ j : Fin s, j.val = k → Circle.Link (p.mark (B j)) d L ρ h t
    (RealMultipliers.word φ (u ++ a)) (RealMultipliers.word φ (v ++ a))

theorem decoding {B : Fin s → List A} {d L j b P : ℕ} {M : ℝ}
    (read : Circle.Detects (fun i => p.mark (B i)) d j M) (hd : d ≤ L)
    (width : ∀ m : ℕ, 0 < m → ∀ u : List A, u.length ≤ b*m →
      closedBall (RealMultipliers.word φ u 0) (period (P*m)) ⊆ RealMultipliers.word φ u '' I)
    (E : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : List A,
      ∀ (X J : Type) (W : X → List A) (R : X → J), (∀ x, (W x ++ a).length ≤ b*m) →
        Stable φ I a W R (E*m) →
        Route.Endpoints (fun i x y => p.relation a B d L ρ (period ((E+1)*m))
          (period (Circle.fine j E P*m)) i (W x) (W y)) R s := by
  obtain ⟨ρ,pos,dec⟩ := Circle.decoder p.base.compact read hd E P
  refine ⟨ρ,pos,?_⟩
  filter_upwards [dec,eventually_gt_atTop 0] with m dm pm
  intro a X J W R len stable
  refine dm X J (fun x => RealMultipliers.word φ (W x ++ a)) R _
    (fun _ => p.stays _) (fun x => ⟨_,width m pm _ (len x)⟩) ?_ (fun j _ _ edge => edge j rfl)
  intro x y close
  apply stable
  intro z hz
  rw [dist_eq_norm]
  exact close z hz


end Ground

end CutOverlaps.History.Disks
