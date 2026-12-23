import CutOverlaps.HistoryInterpolationProduct

/-! Distortion compares each actual image secant to the
denominator of an interpolation factor, even at a tiny scale. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {d n m : ℕ} {x y r K M H : ℝ} {f g h : ℝ → ℝ}
variable {z : Fin d → ℝ} {i j : Fin d}

structure Nodes (z : Fin d → ℝ) (f : ℝ → ℝ) (K : ℝ) : Prop where
  large : 1 ≤ K
  loc : ∀ i, z i ∈ seg
  inj : Function.Injective (f ∘ z)
  ratio : ∀ i j, i ≠ j → ∀ x ∈ seg, ∀ y ∈ seg,
    |f x-f y| ≤ K * |f (z i) - f (z j)| * |x-y|

theorem nodes (G : Generators σ) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (z : Fin d → ℝ) (inj : Function.Injective z) (loc : ∀ i, z i ∈ seg) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B : Piece G, Nodes z (line B) K := by
  obtain ⟨M,big,all⟩ := Jet.normalized G hol 1
  let price := fun p : Fin d × Fin d => M / |z p.1 - z p.2|
  obtain ⟨L,pay⟩ := (finite_range price).bddAbove
  let K := max 1 L
  have k : 1 ≤ K := le_max_left _ _
  refine ⟨K,k,fun B => ⟨k,loc,?_,?_⟩⟩
  · intro i j eq
    apply inj
    have h := (bounds B (loc i) (loc j)).1
    change line B (z i) = line B (z j) at eq
    rw [eq,sub_self,abs_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h (pow_pos G.lo_pos _)))
  intro i j ne x hx y hy
  have delta := abs_pos.mpr (sub_ne_zero.mpr (inj.ne ne))
  have cmp : M ≤ K*|z i-z j| := (div_le_iff₀ delta).mp
    ((pay (mem_range_self (i,j))).trans (le_max_right _ _))
  obtain ⟨f,ext,an,bd⟩ := all B.value.property
  have eq := agrees (U := B) ext
  obtain ⟨u,hu,first⟩ := Jet.secant an.differentiableOn hy hx
  obtain ⟨v,hv,second⟩ := Jet.secant an.differentiableOn (loc j) (loc i)
  rw [eq hx,eq hy,eq (loc i),eq (loc j),first,second,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have est := bd _ hu _ hv 1 Nat.one_pos le_rfl
  rw [iteratedDeriv_one] at est
  exact est.trans ((mul_le_mul_of_nonneg_right cmp (abs_nonneg _)).trans_eq (by ring))

end CutOverlaps.History.Cylinder
