import CutOverlaps.HistoryMotion
import CutOverlaps.SegmentReports
import CutOverlaps.AngleProducts

/-! An actual inverse branch on the compact complex domain gives
a holomorphic state on its interior. Quantitative constants come from
the one-letter inverse room, not from a separate history assumption. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

open Filter Topology
variable {A : Type*} {φ : A → ℂ → ℂ} {U V O : Set ℂ} {x y : Path A}
  {D d : ℕ} {δ : ℝ} {R : ℂ → ℂ}

theorem act (φ : A → ℂ → ℂ) (x : Path A) (b d : ℕ) :
    AnalyticOverlaps.Field.word φ (letters x b d) =
      composeMaps φ d (MobiusOverlaps.Cuts.shift b x) := by
  induction d with
  | zero => simp [letters,AnalyticOverlaps.Field.word,composeMaps]
  | succ d ih =>
    have eq : letters x b (d+1) = x ((b:ℤ)+d) :: letters x b d := by
      rw [letters,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
      rfl
    rw [eq,AnalyticOverlaps.Field.word,ih,composeMaps]
    simp [MobiusOverlaps.Cuts.shift,add_comm]

theorem append (φ : A → ℂ → ℂ) (x : Path A) (b d : ℕ) :
    composeMaps φ (b+d) x =
      composeMaps φ b x ∘ AnalyticOverlaps.Field.word φ (letters x b d) := by
  rw [TestGeometry.compose_add,act]

theorem regular_word (q : RegularSystem φ U V) (d : ℕ) (x : Path A) :
    Nonsingular (composeMaps φ d x) V := by
  induction d with
  | zero =>
    exact fun z _ => ⟨1,one_ne_zero,hasStrictDerivAt_id z⟩
  | succ d ih =>
    intro z hz
    obtain ⟨a,ha,h⟩ := q.regular (x d) z hz
    obtain ⟨b,hb,k⟩ := ih _ (q.sub (q.forward (x d) hz))
    exact ⟨b*a,mul_ne_zero hb ha,k.comp z h⟩

theorem injective_word (q : RegularSystem φ U V) (d : ℕ) (x : Path A) :
    InjOn (composeMaps φ d x) V := by
  induction d with
  | zero => exact injOn_id V
  | succ d ih =>
    exact ih.comp (q.injective (x d)) (fun _ hz => q.sub (q.forward _ hz))

theorem nonexpanding (q : RegularSystem φ U V) (d : ℕ) (x : Path A)
    {u v : ℂ} (hu : u ∈ V) (hv : v ∈ V) :
    dist (composeMaps φ d x u) (composeMaps φ d x v) ≤ dist u v := by
  induction d generalizing u v with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (q.sub (q.forward (x d) hu)) (q.sub (q.forward (x d) hv))).trans (q.weak _ hu hv)

theorem value_outer (q : RegularSystem φ U V) (d : ℕ) (x : Path A) (z : V) :
    (((multiply q.outer d x).map z):ℂ) = composeMaps φ d x z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [multiply,Action.product_apply,ih]
    rfl

structure Solution (φ : A → ℂ → ℂ) (U V : Set ℂ) (d : ℕ) (x y : Path A) (R : ℂ → ℂ) : Prop where
  maps : MapsTo R U V
  analytic : AnalyticOnNhd ℂ R (interior U)
  identifies : ∀ z ∈ U, composeMaps φ d y (R z) = composeMaps φ d x z

theorem analytic_state (q : RegularSystem φ U V) (h : ContinuousOn R U)
    (hr : MapsTo R U V) (he : ∀ z ∈ U, composeMaps φ d y (R z) = composeMaps φ d x z) :
    AnalyticOnNhd ℂ R (interior U) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_interior
  intro z hz
  have hu := interior_subset hz
  obtain ⟨a,ha,hd⟩ := regular_word q d y (R z) (hr hu)
  have inv := (hd.to_localInverse ha).hasDerivAt.differentiableAt
  rw [he z hu] at inv
  have hc := (h z hu).continuousAt (mem_interior_iff_mem_nhds.mp hz)
  refine DifferentiableAt.differentiableWithinAt
    ((inv.comp z (q.word_diff d x (q.sub hu))).congr_of_eventuallyEq ?_)
  filter_upwards [hc.eventually (hd.eventually_left_inverse ha),
    mem_interior_iff_mem_nhds.mp hz] with w hw hw'
  simp only [Function.comp_apply,← he w hw',hw]

theorem solve (q : RegularSystem φ U V) (h : Branch q.extension d x y δ) :
    ∃ R, Solution φ U V d x y R ∧ ∀ z ∈ U, ‖R z - z‖ ≤ δ := by
  obtain ⟨H,hH⟩ := h
  let r : ℂ → ℂ := fun z => if hz : z ∈ U then H ⟨z,hz⟩ else z
  have value (z : U) : r z = (H z : ℂ) := by simp [r,z.property]
  have hc : ContinuousOn r U := by
    rw [continuousOn_iff_continuous_restrict]
    have eq : U.restrict r = fun z : U => (H z : ℂ) := funext value
    rw [eq]
    exact continuous_subtype_val.comp H.continuous
  have hm : MapsTo r U V := by
    intro z hz
    rw [value ⟨z,hz⟩]
    exact (H ⟨z,hz⟩).property
  have he (z : ℂ) (hz : z ∈ U) : composeMaps φ d y (r z) = composeMaps φ d x z := by
    have eq := congrArg Subtype.val (hH ⟨z,hz⟩).1
    change (((multiply q.outer d y).map (H ⟨z,hz⟩)):ℂ) =
      (((multiply q.outer d x).map (q.extension.incl ⟨z,hz⟩)):ℂ) at eq
    rw [value_outer,value_outer] at eq
    rw [value ⟨z,hz⟩]
    exact eq
  refine ⟨r,⟨hm, analytic_state q hc hm he, he⟩,?_⟩
  intro z hz
  rw [← dist_eq_norm,value ⟨z,hz⟩]
  exact (hH ⟨z,hz⟩).2

end CutOverlaps.History
