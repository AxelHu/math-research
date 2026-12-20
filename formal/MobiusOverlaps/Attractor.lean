import MobiusOverlaps.Digits
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Construct the compact attractor by a decreasing intersection of
images of the unit ball. Surjectivity onto the intersection uses
finiteness of the alphabet and injectivity on that ball. -/

noncomputable section
open Set Metric
open scoped Classical
namespace MobiusOverlaps.Example
open Normal

theorem closed_unit : IsCompact unit := by
  have cont : Continuous sq := by unfold sq norm2; fun_prop
  apply (isCompact_closedBall (0 : Point) 1).of_isClosed_subset
    (isClosed_le cont continuous_const)
  intro x hx
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  simp only [max_le_iff,Real.norm_eq_abs]
  obtain ⟨a,b,c,d⟩ := x
  change a^2 + (b^2 + c^2 + d^2) ≤ 1 at hx
  have aux (u : ℝ) (hu : u^2 ≤ 1) : |u| ≤ 1 :=
    (sq_le_sq₀ (abs_nonneg u) zero_le_one).mp (by simpa using hu)
  exact ⟨aux a (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    aux b (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    aux c (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    aux d (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩

theorem continuous_rotate (a : Bool) : Continuous (rotate a) := by
  cases a <;> unfold rotate turn numerator <;> simp only [Bool.false_eq_true,if_false,if_true]
    <;> fun_prop

theorem continuous_step (a : Letter) : ContinuousOn (step a) unit := by
  have c : ContinuousOn special unit := by
    have d : Continuous den := by unfold den sq norm2; fun_prop
    have n : Continuous num := by unfold num axis sq norm2; fun_prop
    exact (d.continuousOn.inv₀ fun _ hx => (den_pos hx).ne').smul n.continuousOn
  have b (i : Bool) : ContinuousOn (body i) unit := by
    cases i
    · exact continuousOn_const.smul continuousOn_id
    · exact (continuousOn_const.smul c).add continuousOn_const
  exact (b a.1).comp (continuous_rotate a.2).continuousOn (fun _ hx => spin_unit _ hx)

theorem step_unit (a : Letter) {x : Point} (hx : x ∈ unit) : step a x ∈ unit :=
  maps_unit _ (spin_unit _ hx)

theorem step_injective (a : Letter) : InjOn (step a) unit := by
  intro x hx y hy eq
  apply Option.some.inj
  apply letter_injective a
  rw [letter_step a hx,letter_step a hy,eq]

def layer : ℕ → Set Point
  | 0 => unit
  | n+1 => ⋃ a : Letter, step a '' layer n

theorem nested : Antitone layer := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨a,_,hy,rfl⟩ := mem_iUnion.mp hx
    exact step_unit a hy
  | succ n ih =>
    rw [layer,layer]
    exact iUnion_mono fun a => image_mono ih

theorem layer_unit (n : ℕ) : layer n ⊆ unit := nested (Nat.zero_le n)

theorem layer_compact (n : ℕ) : IsCompact (layer n) := by
  induction n with
  | zero => exact closed_unit
  | succ n ih =>
    rw [layer]
    exact isCompact_iUnion fun a => ih.image_of_continuousOn ((continuous_step a).mono (layer_unit n))

def attractor : Set Point := ⋂ n, layer n

theorem in_unit : attractor ⊆ unit := iInter_subset layer 0

theorem compact : IsCompact attractor :=
  closed_unit.of_isClosed_subset (isClosed_iInter fun n => (layer_compact n).isClosed) in_unit

theorem contains_zero : (0 : Point) ∈ attractor := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact show sq 0 ≤ 1 by simp
  | succ n ih =>
    rw [layer]
    exact mem_iUnion.mpr ⟨(false,false),0,ih,by simp [step,body]⟩

theorem forward (a : Letter) {x : Point} (hx : x ∈ attractor) : step a x ∈ attractor := by
  apply mem_iInter.mpr
  rintro (_|n)
  · exact step_unit a (in_unit hx)
  · rw [layer]
    exact mem_iUnion.mpr ⟨a,x,mem_iInter.mp hx _,rfl⟩

theorem backward {x : Point} (hx : x ∈ attractor) :
    ∃ a : Letter, ∃ y ∈ attractor, step a y = x := by
  have letter : ∃ a : Letter, ∀ n, x ∈ step a '' layer n := by
    by_contra! fail
    choose n bad using fail
    obtain ⟨N,hN⟩ := Finite.bddAbove_range n
    have h := mem_iInter.mp hx (N+1)
    rw [layer] at h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact bad a (image_mono (nested (hN (mem_range_self a))) ha)
  obtain ⟨a,all⟩ := letter
  obtain ⟨y,hy,ey⟩ := all 0
  refine ⟨a,y,mem_iInter.mpr ?_,ey⟩
  intro n
  obtain ⟨z,hz,ez⟩ := all n
  rw [step_injective a hy (layer_unit n hz) (ey.trans ez.symm)]
  exact hz

theorem invariant : attractor = ⋃ a : Letter, step a '' attractor := by
  ext x
  simpa only [mem_iUnion,mem_image] using
    (show x ∈ attractor ↔ ∃ a, ∃ y ∈ attractor, step a y = x from
      ⟨backward,by rintro ⟨a,y,hy,rfl⟩; exact forward a hy⟩)

end MobiusOverlaps.Example
