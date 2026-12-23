import CutOverlaps.ClockPacketReport
import CutOverlaps.ClockPacketRoot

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

variable {c N L₀ : ℕ} {T : Set (Path q.A)} {η : ℝ}

def Focus (r : Original G q) (z : Fin d → ℝ)
    (B u β : ℝ) (m b F : ℕ) : Prop :=
  ∀ v L : ℕ, v+F ≤ L → ∀ P Q : Piece G, P.cost + F ≤ v → ∀ i,
    period (v+b) < |line P (z i) - line Q (z i)| →
    |line Q (z i) - line P (z i)| ≤ B*period v →
    (∀ x ∈ Line.segment, ∀ y ∈ Line.segment,
      |(line Q x-line P x)-(line Q y-line P y)| ≤ B*period v*|x-y|) →
    ∃ γ, β ≤ (row q m).real (successful r m L (u*period v/8) γ P Q)*γ

theorem Draw.focus (D : Distortion.Data G.map Line.segment) (p : Draw r f g s h)
    {R J : ℕ} (win : Window D m R J h n)
    (freq : Frequent q R n η) (hn : 1 ≤ n) (hm : 1 ≤ m) (short : h ≤ N*n)
    (le : ∀ a, (r.piece a).length ≤ N*n) (small : 2*History.Tail.toll D+1 ≤ n)
    (set : Settings B u η (period b) c) (regular : Smooth D B)
    (hx : x ∈ Line.segment) (gx : G.map g x = x)
    (ds : d ≤ s) (ready : B*G.hi^(s-d) ≤ u/4)
    (enough : β ≤ volume D d m N η * margin D B η (period b) c m)
    {F : ℕ} (room : lead G N m R c * n ≤ F) (fine : period F ≤ u/8) :
    Focus r (nodes G f x d) B u β m b F := by
  intro v L reach P Q high i low up lip
  have pay : P.cost + lead G N m R c*n ≤ v := by
    rw [← Nat.cast_mul]
    exact (add_le_add le_rfl (Nat.cast_le.mpr room)).trans high
  have end' : period L ≤ u*period v/8 := by
    have z : period L ≤ period (v+F) := tolerance_anti (by exact_mod_cast reach)
    rw [split_period] at z
    linarith only [z,mul_le_mul_of_nonneg_left fine (period_pos v).le]
  rw [split_period,mul_comm,abs_sub_comm] at low
  exact ⟨_,enough.trans (mul_le_mul_of_nonneg_right
    (mass D p win freq hn hm short le small set regular hx gx ds ready P Q pay end' i low.le up lip)
    (margin_pos D set (period_pos _) _).le)⟩

end DistinctPressure.PacketGain.Clock
