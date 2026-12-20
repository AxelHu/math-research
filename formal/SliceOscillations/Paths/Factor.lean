import SliceOscillations.Paths.Minimal

/-! Every continuous observation transforming by an isometry factors uniquely
through the direction. The factor map is evaluation on the zero section. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Factor

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks

variable {Y : Type*} [MetricSpace Y] {X : Set Space} {F : Space → Y}

def Preserved (X : Set Space) (F : Space → Y) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, dist (F (move 1 p)) (F (move 1 q)) = dist (F p) (F q)

theorem steps (stable : Minimal.Stable X) (h : Preserved X F)
    {p q : Space} (m : p ∈ X) (n : q ∈ X) (k : ℕ) :
    dist (F (move k p)) (F (move k q)) = dist (F p) (F q) := by
  induction k with
  | zero => simp only [move,turn,zero_smul,add_zero,zero_add,Prod.mk.eta]
  | succ k ih =>
    rw [← move_add p k 1,← move_add q k 1]
    exact (h _ (Minimal.all_steps stable m k) _ (Minimal.all_steps stable n k)).trans ih

theorem constant (stable : Minimal.Stable X) (closed : IsClosed X)
    (c : ContinuousOn F X) (h : Preserved X F)
    {p q : Space} (m : p ∈ X) (n : q ∈ X) (w : Fibres.Proximal p q) : F p = F q := by
  obtain ⟨r,s,_,l,t⟩ := w
  have a : ∀ᶠ j in atTop, move (s j) p ∈ X :=
    Eventually.of_forall fun _ => Minimal.all_steps stable m _
  have b : ∀ᶠ j in atTop, move (s j) q ∈ X :=
    Eventually.of_forall fun _ => Minimal.all_steps stable n _
  have d := c _ (closed.mem_of_tendsto l a)
  have u := (d.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l,a⟩)).dist
    (d.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨t,b⟩))
  have v : Tendsto (fun _ : ℕ => dist (F p) (F q)) atTop (𝓝 0) := by
    simpa only [comp_def,dist_self,steps stable h m n] using u
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds v)

theorem descends (stable : Minimal.Stable X) (closed : IsClosed X)
    (a : ∀ p ∈ X, Order.Under p) (z : range Tracks.zero ⊆ X)
    (c : ContinuousOn F X) (h : Preserved X F) :
    ∃! g : Torus → Y, Continuous g ∧ ∀ p ∈ X, F p = g p.1 := by
  have m (v : Torus) : Tracks.zero v ∈ X := z (mem_range_self _)
  refine ⟨F ∘ Tracks.zero,⟨c.comp_continuous Tracks.continuous_zero m,?_⟩,?_⟩
  · intro p b
    exact constant stable closed c h b (m p.1) ((Fibres.iff (a _ b) (a _ (m p.1))).mpr rfl)
  intro g b
  exact funext fun v => (b.2 _ (m v)).symm

end SliceOscillations.Paths.Factor
