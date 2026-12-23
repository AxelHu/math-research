import CutOverlaps.HistoryCylinderWindow

/-! With the outer length unrestricted in the choice of markers,
choose one report exponent uniform over the whole row. -/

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

variable {E M H : ℕ} {P : ℝ}

theorem windows (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (hz : z ∈ seg) (center : h.C z = 0)
    (eq : ∀ x ∈ seg, h.C (G.map i x) = c * h.C x)
    (mark : ∀ j, ∀ t : unitInterval, (C j).C t = h.C ((B j).act t))
    (widths : ∀ N, ∀ U : Piece G, U.length ≤ b*N → period (M*N) ≤ |gap (line U)|)
    (det : Recovery.Detects C d n P) (hd : 0 < d) (le : d ≤ D) (scale : E ≤ M)
    (growth : ∃ p : ℕ, ∀ᶠ m in atTop, m ≤ p*k m)
    (speed : Speed (fun m => c^k m) d D (M+1) (Recovery.fine n M))
    (H : ℕ) :
    ∃ F : ℕ, ∀ᶠ m in atTop, Nonempty (Window (anchor G i (k m)) B m b E H F) := by
  let a := fun m => anchor G i (k m)
  let T := Recovery.fine n M
  obtain ⟨r,pr,decode⟩ := decoding widths det le scale
  obtain ⟨L,big,ch⟩ := Scaled.charts C
  obtain ⟨δ,pδ,go⟩ := step hol hz center eq mark big ch speed hd le pr
  obtain ⟨γ,cost⟩ := tagged pδ (limit G L b)
  have quick : Fast (fun m => G.hi^(a m).length) := fast growth G.family.hi_nonneg G.hi_lt
  obtain ⟨F,report⟩ := Cylinder.compare hol a quick (max b H) (T+1)
  refine ⟨F,?_⟩
  filter_upwards [decode,go,cost,report,eventually_ge_atTop 1] with m dec ok fee cmp m1
  let e := relation C d D r (period ((M+1)*m)) (period (T*m)) (a m)
  let tag := fun j W => stamp m (limit G L b) γ ((C j).C ∘ input W (a m))
  refine ⟨e,tag,?_,fun {X J} W R => dec _ X J W R,?_⟩
  · intro j W i _
    exact Recovery.idle (line_maps _) pr.le (period_pos _).le (period_pos _).le
  intro N ge j A A' U V S lu lv len near same j' hj
  have he : j' = j := Fin.ext hj
  subst j'
  refine ok j A A' U V (fee (logged (ch j) m1 lu) (logged (ch j) m1 lv) same) ?_
  have large := len.trans (Nat.mul_le_mul_right N (le_max_right b H))
  have light := lu.trans (Nat.mul_le_mul_right m (le_max_left b H))
  apply cmp N ge (prefixMap A (a m) (B j) U) (prefixMap A' (a m) (B j) V) S
    _ _ _ near
  · exact (Nat.le_add_left _ _).trans light
  · exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans large
  exact (Nat.le_add_right _ _).trans large

end CutOverlaps.History.Cylinder
