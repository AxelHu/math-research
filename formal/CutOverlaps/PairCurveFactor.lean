import CutOverlaps.PairCurveWindow
import CutOverlaps.PairCurveChoice

/-! A marker at the same position in two equal-length words.
A long linear prefix suppresses the distortion of every external
word. Its own contribution cancels exactly. -/

noncomputable section
open Set Filter Topology Function MobiusOverlaps.Cuts
namespace CutOverlaps.Curve.Model
open TestGeometry

variable {A : Type*} [Nonempty A] {Ω Z : Set ℂ} {f : A → ℂ → ℂ}
    (m : Model Ω f) (d : Distortion.Data f Z) (sub : Z ⊆ m.locus)
    {l b : ℕ} (a : A) (T : Word A l) (n : ℕ)

def side : Word A (n+(1+l)) :=
  Fin.append (fun _ : Fin n => m.ref) (Fin.append (fun _ : Fin 1 => a) T)

def pair (bit : Bool) : Word A (n+(1+l)) :=
  m.side (if bit then m.ref else a) T n

theorem linear_reading {z : ℂ} (hz : z ∈ Ω) :
    observation f (fun _ : Fin n => m.ref) z = Angles.radial ((m.ratio:ℂ)^n) := by
  have eq : (f m.ref)^[n] =ᶠ[𝓝 z] fun t => (m.ratio:ℂ)^n*t :=
    (m.family.op.eventually_mem hz).mono (m.powers n)
  unfold observation reading
  rw [product_repeat,eq.deriv_eq,((hasDerivAt_id' z).const_mul ((m.ratio:ℂ)^n)).deriv,mul_one]

include d sub in
theorem side_reading {x : ℂ} (hx : x ∈ Z) :
    observation f (m.side a T n) x =
      Angles.radial ((m.ratio:ℂ)^n) +
      (reading (f a) (product f T x) + observation f T x) := by
  rw [side,Curve.append d _ _ hx,m.linear_reading n (m.inside (sub (forward d _ hx))),
    Curve.append d _ _ hx]
  unfold observation
  rw [product_one]


def remainder (W : Word A b) (x : ℂ) : ℝ :=
  observation f W (product f (m.pair a T n false) x) -
  observation f W (product f (m.pair a T n true) x) - Angles.radial (m.ratio:ℂ)

include d sub in
theorem expansion (W : Word A b) {x : ℂ} (hx : x ∈ Z) :
    signal f (m.pair a T n) W x =
      reading (f a) (product f T x) + m.remainder a T n W x := by
  have first : observation f (m.pair a T n false) x =
      Angles.radial ((m.ratio:ℂ)^n) +
      (reading (f a) (product f T x) + observation f T x) :=
    m.side_reading d sub a T n hx
  have second : observation f (m.pair a T n true) x =
      Angles.radial ((m.ratio:ℂ)^n) +
      (reading (f m.ref) (product f T x) + observation f T x) :=
    m.side_reading d sub m.ref T n hx
  have value : reading (f m.ref) (product f T x) = Angles.radial (m.ratio:ℂ) :=
    congrArg Angles.radial (m.const_deriv _ (m.inside (sub (forward d T hx))))
  rw [signal,Curve.append d _ _ hx,Curve.append d _ _ hx,first,second,value,remainder]
  ring

end CutOverlaps.Curve.Model