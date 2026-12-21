import CutOverlaps.PastBadMeasure

/-! The remaining input concerns only the projected marginal.
For every fixed direction the inner cell contains all paths whose
projected points share the same grid address. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)


def projectedCell (k : ℕ) (u : Space K) (x : Path A) :=
  {y : Path A |
    (Natural.grid K).cell k (project u (Natural.code r norm y)) =
      (Natural.grid K).cell k (project u (Natural.code r norm x))}

def projectedTail (w : ℝ) :=
  ∀ t : ℝ, t < w → ∀ b : ℝ, 0 < b → ∀ᶠ k : ℕ in atTop,
    ∀ u : Space K, ‖u‖ = 1 →
      p.law.real {x | bits (p.law.real (projectedCell r norm k u x)) < t*k} ≤ b

variable {α δ w : ℝ}

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem projectedTail.of_nonpositive (hw : w ≤ 0) : projectedTail p r norm w := by
  intro t ht b hb
  filter_upwards with k u _
  have low (x) : 0 ≤ bits (p.law.real (projectedCell r norm k u x)) :=
    bits_nonneg measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have z : t*k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (ht.le.trans hw) (Nat.cast_nonneg k)
  have empty : {x | bits (p.law.real (projectedCell r norm k u x)) < t*k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x => not_lt.mpr (z.trans (low x)))
  rw [empty,measureReal_empty]
  exact hb.le

theorem projectedTail.lowerTail (exactDim : Ball.Exact (Natural.image r norm p) α)
    (slack : α-1+2*δ ≤ w) (input : projectedTail p r norm w) :
    lowerTail p r norm α δ := by
  intro ε pos b hb
  let o : Mode K := ⟨0,Or.inl rfl⟩
  have same : observed r norm o = Natural.code r norm := by
    funext x
    simp [observed,view,project,o]
  have h : Ball.Exact (p.law.map (observed r norm o)) α := same.symm ▸ exactDim
  have full := single_tail p.law _ (observed_meas r norm o) (observed_bound r norm o)
    h (sub_lt_self α pos)
  filter_upwards [full.eventually_lt_const hb,
    input _ ((sub_lt_self _ pos).trans_le slack) b hb] with k identity directional u
  by_cases zero : u.val = 0
  · have eq : u = o := Subtype.ext zero
    rw [eq,bonus,if_pos (show o.val = 0 from rfl),
      show α*k+2*δ*k-2*δ*k-ε*k = (α-ε)*k by ring]
    exact identity.le
  rw [bonus,if_neg zero,
    show α*k+2*δ*k-k-ε*k = (α-1+2*δ-ε)*k by ring]
  exact directional u.val (u.property.resolve_left zero)

end CutOverlaps.Dictionary.Past
