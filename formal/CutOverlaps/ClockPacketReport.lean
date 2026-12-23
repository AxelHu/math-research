import CutOverlaps.ClockPacketSuffix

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

theorem Band.limit {l a b : ℕ} {T : Set (Path q.A)} (bound : Band q l a b T)
    (r : Original G q) {x : Path q.A} (hx : x ∈ T) :
    (r.path l x).cost ≤ b := by
  let U := r.path l x
  have y : (1:ℝ) ∈ Line.segment := ⟨zero_le_one,le_rfl⟩
  have high := History.Tail.span U ⟨0,Line.origin⟩ ⟨1,y⟩
  change dist ((U.act ⟨0,Line.origin⟩ : unitInterval) : ℝ)
    ((U.act ⟨1,y⟩ : unitInterval) : ℝ) ≤ tolerance U.cost at high
  have low := bound.lower x hx _ Line.origin _ y
  rw [path_eval r _ _ Line.origin,path_eval r _ _ y,line_apply _ Line.origin,
    line_apply _ y,Real.dist_eq,zero_sub,abs_neg,abs_one] at low
  apply (History.Tail.low_cost _).mpr
  rw [tolerance_nat,one_div,inv_pow,inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ)<2^b)]
  rw [mul_comm]
  exact low.trans (mul_le_mul_of_nonneg_left high (by positivity : (0:ℝ) ≤ 2^b))

theorem terminal (r : Original G q) (size : ∀ a, n ≤ (r.piece a).length)
    (loc : ∀ i, z i ∈ Line.segment) (good : Accurate G z B (t*n) w)
    (vw : v ≤ w) (cap : B*period v ≤ period L)
    {u : ℕ} {budget : ℝ}
    (price : entropy q.paths univ (tier q k t j z v) (blank _) ≤ pointPrice q u + budget) :
    Efficient q (k+t) L u budget := by
  obtain ⟨F,read,cost⟩ := numbered q _ (tier_known q k t j z v)
  refine ⟨F,?_,cost.le.trans price⟩
  intro a b h p hp
  have bound := (accurate r size loc good vw (read a b h)).1 p hp
  rw [Real.dist_eq,product,product,path_eval r _ _ hp,path_eval r _ (MobiusOverlaps.Cuts.extend b) hp]
  exact bound.trans cap

end DistinctPressure.PacketGain.Clock
