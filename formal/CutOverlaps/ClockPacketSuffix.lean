import CutOverlaps.ClockPacketTier
import CutOverlaps.HistoryInterpolation

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {l L : ℕ} {e γ β : ℝ} {P Q : Piece G}

variable {k t v j n b a w : ℕ} {B : ℝ} {z : Fin d → ℝ} {u : ℝ}

theorem path_size (r : Original G q) (size : ∀ a, n ≤ (r.piece a).length)
    (t : ℕ) (y : Path q.A) : t*n ≤ (r.path t y).length := by
  induction t with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ i ih =>
    rw [Original.path,Nat.succ_mul]
    exact Nat.add_le_add ih (size _)

theorem common {x y : Path q.A} (r : Original G q) (same : y ∈ (start q k t j).atPoint x)
    {p : ℝ} (hp : p ∈ Line.segment) :
    composeMaps q.f (k+t) y p =
      line ((r.path k y).join (r.path t (shift k x))) p := by
  rw [line_join _ _ hp,compose_add,Function.comp_apply,
    maps_agree q.f t (start_suffix q k t j same),path_eval r t _ hp,
    path_eval r k _ (line_maps _ hp)]

/-- A single interpolation estimate for all scales down to the last grid. -/
def Accurate (G : Generators σ) (z : Fin d → ℝ) (B : ℝ) (t w : ℕ) :=
  ∀ U V A : Piece G, t ≤ A.length → ∀ v ≤ w,
    let F := fun p => line (U.join A) p - line (V.join A) p
    (∀ i, |F (z i)| ≤ period v) →
    (∀ p ∈ Line.segment, |F p| ≤ B*period v) ∧
      (∀ p ∈ Line.segment, ∀ q ∈ Line.segment, |F p-F q| ≤ B*period v*|p-q|)

theorem accurate (r : Original G q) (size : ∀ a, n ≤ (r.piece a).length)
    (loc : ∀ i, z i ∈ Line.segment) (good : Accurate G z B (t*n) w)
    {x y : Path q.A} (vw : v ≤ w) (h : y ∈ (tier q k t j z v).atPoint x) :
    closeTo r (k+t) (r.path (k+t) x) (B*period v) y ∧
    ∀ p ∈ Line.segment, ∀ b ∈ Line.segment,
      |(line (r.path (k+t) y) p - line (r.path (k+t) x) p) -
        (line (r.path (k+t) y) b - line (r.path (k+t) x) b)| ≤ B*period v*|p-b| := by
  have diff := (inspected q k t j z v).range h
  have formula (a : Path q.A) (ha : a ∈ (start q k t j).atPoint x)
      {p : ℝ} (hp : p ∈ Line.segment) :
      line (r.path (k+t) a) p = line ((r.path k a).join (r.path t (shift k x))) p :=
    (path_eval r _ _ hp).symm.trans (common r ha hp)
  have self := (start q k t j).mem x
  have i := good (r.path k y) (r.path k x) _ (path_size r size t (shift k x)) v vw
  dsimp only at i
  have approx := i (fun a => by
    have b := diff a
    unfold samples at b
    rw [common r self (loc a),common r h.1 (loc a),abs_sub_comm] at b
    exact b)
  constructor
  · intro p hp
    rw [formula y h.1 hp,formula x self hp]
    exact approx.1 p hp
  intro p hp c hc
  rw [formula y h.1 hp,formula x self hp,formula y h.1 hc,formula x self hc]
  exact approx.2 p hp c hc

end DistinctPressure.PacketGain.Clock
