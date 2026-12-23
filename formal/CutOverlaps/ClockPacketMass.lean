import CutOverlaps.ClockPacketTarget

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {v c L n N b J : ℕ} {B u η α : ℝ} (D : Distortion.Data G.map Line.segment)

def shifted (P : Piece G) (r : Original G q) (w : Word q.A m) :=
  line (P.join (r.row w))

def successful (r : Original G q) (m L : ℕ) (e γ : ℝ) (P Q : Piece G) :=
  {w : Word q.A m | Responds q (shifted P r w) (shifted Q r w) L e γ}

theorem Draw.mass (p : Draw r f g s h) (win : Window D m b J h n)
    (freq : Frequent q b n η) (hn : 1 ≤ n) (hm : 1 ≤ m) (short : h ≤ N*n)
    (le : ∀ a, (r.piece a).length ≤ N*n) (small : 2*History.Tail.toll D+1 ≤ n)
    (set : Settings B u η α c) (regular : Smooth D B)
    (hx : x ∈ Line.segment) (gx : G.map g x = x)
    (ds : d ≤ s) (ready : B*G.hi^(s-d) ≤ u/4)
    (P Q : Piece G) (high : P.cost + lead G N m b c*n ≤ v)
    (fine : period L ≤ u*period v/8) (i : Fin d)
    (low : α*period v ≤ |line Q (nodes G f x d i) - line P (nodes G f x d i)|)
    (upper : |line Q (nodes G f x d i) - line P (nodes G f x d i)| ≤ B*period v)
    (lip : ∀ a ∈ Line.segment, ∀ b ∈ Line.segment,
      |(line Q a - line P a) - (line Q b - line P b)| ≤ B*period v*|a-b|) :
    volume D d m N η ≤ (row q m).real
      (successful r m L (u*period v/8) (margin D B η α c m) P Q) := by
  let j : Fin (s+1) := ⟨i.val,by omega⟩
  let z := nodes G f x d i
  have hz : z ∈ Line.segment := line_maps _ hx
  let shift := (line Q z - line P z) / period v
  have ep := period_pos v
  have eq : |shift| = |line Q z - line P z| / period v := by
    unfold shift
    rw [abs_div,abs_of_pos ep]
  apply success D p win freq set.signal hn short le small j i.isLt P high
  intro w hw t l cl good hit
  refine target D set regular P Q _ (d := shift) (by rw [eq];exact (le_div_iff₀ ep).mpr low)
    (by rw [eq];exact (div_le_iff₀ ep).mpr upper) ?_ fine cl good hit
  intro y hy
  let a := line (r.row (p.run t w)) y
  have ha : a ∈ Line.segment := line_maps _ hy
  have near : |a-z| ≤ G.hi^(s-d) := p.near hm hx gx i j rfl hw t hy
  have h := (lip a ha z hz).trans
    (mul_le_mul_of_nonneg_left near (mul_nonneg (zero_le_one.trans set.big) ep.le))
  have cap : B*period v*G.hi^(s-d) ≤ u/4*period v := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ready ep.le
  rw [show line P a/period v + shift - line Q a/period v =
    ((line Q z - line P z) - (line Q a - line P a)) / period v by unfold shift; ring,
    abs_div,abs_of_pos ep,abs_sub_comm,div_le_iff₀ ep]
  exact h.trans cap

end DistinctPressure.PacketGain.Clock
