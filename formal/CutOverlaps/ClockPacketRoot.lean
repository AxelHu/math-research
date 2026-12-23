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

variable {T : Set (Path q.A)} {r₀ : ℕ}

theorem in_unit (q : Source K) (l : ℕ) {p : ℝ} (hp : p ∈ Line.segment)
    (x y : Path q.A) : |composeMaps q.f l x p - composeMaps q.f l y p| ≤ period 0 := by
  rw [←Real.dist_eq,period,tolerance_nat,pow_zero]
  exact Clock.span _ _ (compose_invariant q.sys.forward l x hp)
    (compose_invariant q.sys.forward l y hp)

theorem Band.at_root (h : Band q (k+t) a b T) (loc : ∀ i, z i ∈ Line.segment)
    (small : r₀ + 2 ≤ a) (cost : r₀ + 2 ≤ j)
    (x : Path q.A) (hx : x ∈ T) (y : Path q.A) (hy : y ∈ T) (same : y ∈ (start q k t j).atPoint x)
    (i : Fin d) : |samples q (k+t) z x i - samples q (k+t) z y i| ≤ period r₀ := by
  have c (u) (hu : u ∈ T) : |samples q (k+t) z u i - leftPoint q (k+t) u| ≤ period (r₀+2) := by
    rw [←Real.dist_eq]
    refine (h.upper u hu _ (loc i) _ Line.origin).trans ?_
    exact (mul_le_of_le_one_right (period_pos _).le
      (Clock.span _ _ (loc i) Line.origin)).trans (tolerance_anti (by exact_mod_cast small))
  have d := (Phase.close ((address_at q (k+t) j x y).mp same.1).symm).trans
    (show period j ≤ period (r₀+2) from tolerance_anti (by exact_mod_cast cost))
  rw [fourfold]
  obtain ⟨x1,x2⟩ := abs_le.mp (c x hx)
  obtain ⟨y1,y2⟩ := abs_le.mp (c y hy)
  obtain ⟨d1,d2⟩ := abs_le.mp d
  apply abs_le.mpr
  constructor <;> linarith only [x1,x2,y1,y2,d1,d2,period_pos (r₀+2)]

theorem Band.root_price (h : Band q (k+t) a b T) (loc : ∀ i, z i ∈ Line.segment)
    (vj : v ≥ j) :
    entropy q.paths univ (tier q k t j z v) (start q k t j) ≤
      ((v:ℝ) - min (a:ℝ) j + 4)*d + (1 + q.paths.real Tᶜ * (((v:ℝ)+2)*d)) := by
  let y := min a j - 2
  have yv : y ≤ v := by dsimp only [y]; omega
  have ss : 0+v = y+(v-y) := by omega
  have read : Inspect (start q k t j) (tier q k t j z v) (samples q (k+t) z) (0+v) := by
    rw [Nat.zero_add]
    exact inspected q _ _ _ _ _
  apply le_trans (read.except q.paths ss h.meas
    (fun x y _ i => in_unit q (k+t) (loc i) x y) ?_)
  · apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℝ) ≤ d)
    rw [Nat.cast_sub yv,←Nat.cast_min]
    have le : ((min a j:ℕ):ℝ) ≤ y+2 := by
      exact_mod_cast (show min a j ≤ y+2 by dsimp [y]; omega)
    linarith only [le]
  by_cases pos : 2 ≤ min a j
  · exact h.at_root loc (by dsimp [y]; omega) (by dsimp [y]; omega)
  rw [show y = 0 by dsimp [y]; omega]
  exact fun x _ y _ _ i => in_unit q (k+t) (loc i) x y

end DistinctPressure.PacketGain.Clock
