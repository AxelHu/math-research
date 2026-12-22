import CutOverlaps.PairAxisAffine

/-! Two distinct test points determine each affine function.
Thus restricting the entire real affine system to [0,1]
neither loses nor creates a single equality of words. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve.AxisModel
open Components History TestGeometry

theorem coeff {𝕜 : Type*} [Field 𝕜] {a b c d x y : 𝕜}
    (ne : x ≠ y) (hx : a*x+b=c*x+d) (hy : a*y+b=c*y+d) : a = c ∧ b = d := by
  have eq : a = c := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination hx-hy
  rw [eq] at hx
  exact ⟨eq,add_left_cancel hx⟩

variable {A : Type*} {U : Set ℂ} {f : A → ℂ → ℂ} (m : AxisModel U f)

theorem products (n : ℕ) (v w : Path A) :
    EqOn (composeMaps f n v) (composeMaps f n w) U ↔
      EqOn (composeMaps m.line n v) (composeMaps m.line n w) Line.segment := by
  obtain ⟨a,b,outerV,realV⟩ := m.affine n v
  obtain ⟨c,d,outerW,realW⟩ := m.affine n w
  constructor
  · intro same
    have eq (z : ℂ) (hz : z ∈ U) : (a:ℂ)*z+b=(c:ℂ)*z+d := by
      rw [←outerV z hz,←outerW z hz]
      exact same hz
    obtain ⟨j,move⟩ := m.family.moves _ m.midpoint
    obtain ⟨s,t⟩ := coeff move (eq _ ((m.family.letter j).maps m.midpoint)) (eq _ m.midpoint)
    intro x _
    rw [realV,realW,Complex.ofReal_injective s,Complex.ofReal_injective t]
  intro same
  have eq (x : ℝ) (hx : x ∈ Line.segment) : a*x+b=c*x+d := by
    rw [←realV x,←realW x]
    exact same hx
  obtain ⟨s,t⟩ := coeff zero_ne_one (eq _ Line.origin) (eq _ Line.endpoint)
  intro z hz
  rw [outerV _ hz,outerW _ hz,s,t]

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem labels : originalLabel f U = originalLabel m.line Line.segment := by
  funext n
  apply Cells.ext
  intro w
  ext v
  rw [original_eq,m.products]
  change _ ↔ (fun z : Line.segment => composeMaps m.line n (extend (block 0 n v)) z) =
    fun z : Line.segment => composeMaps m.line n (extend (block 0 n w)) z
  rw [maps_agree m.line n (read_extend _),maps_agree m.line n (read_extend _)]
  exact ⟨fun eq => funext fun z => eq z.property,fun eq x hx => congrFun eq ⟨x,hx⟩⟩

end CutOverlaps.Curve.AxisModel