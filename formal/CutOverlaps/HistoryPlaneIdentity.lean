import CutOverlaps.HistoryPlaneWindow

/-! A lifted logarithmic derivative difference for the two chosen
branches. Exponentiation gives the exact ratio of ordinary complex
derivatives for every outer word, at every point in the core. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

namespace Reference
open Function

variable [Nonempty A] (c : Reference f K Δ)

def choice (j : A) (n : ℕ) (T : Word A k) (bit : Bool) : Word A (n+(1+k)) :=
  Fin.append (fun _ : Fin n => c.i)
    (Fin.append (fun _ : Fin 1 => cond bit c.i j) T)

theorem read_choice (j : A) (n : ℕ) (T : Word A k) (bit : Bool) :
    product f (c.choice j n T bit) = c.arm n (cond bit c.i j) ∘ product f T := by
  rw [choice,product_append,product_append,product_repeat,product_one]
  rfl

omit [Nonempty A] in
theorem distinct {j : A} (ne : j ≠ c.i) (n : ℕ) (T : Word A k) :
    c.choice j n T false ≠ c.choice j n T true := by
  intro eq
  have hit := congrFun eq (Fin.natAdd n (Fin.castAdd k (0 : Fin 1)))
  simp only [choice,Fin.append_right,Fin.append_left,cond_false,cond_true] at hit
  exact ne hit

theorem residue_exp (W : Word A m) (hz : z ∈ K) :
    Complex.exp (c.residue W z) =
      (deriv (product f W) z / deriv (product f W) c.o) / deriv c.H z := by
  rw [residue,Complex.exp_sub,
    localLog_exp (norm_pos_iff.mp (Curve.positive c.d W hz))
      (norm_pos_iff.mp (Curve.positive c.d W c.mem)),
    localLog_exp (c.coord.regular _ (c.sub hz)) (c.coord.regular _ c.coord.center),c.norm,div_one]

theorem derivative_factor (n : ℕ) (j : A) (W : Word A m) (hz : z ∈ K) :
    deriv (product f W ∘ c.arm n j) z =
      Complex.exp (c.residue W (c.arm n j z)) * twist c.H (f j) z *
        (deriv (product f W) c.o * c.multiplier^n * deriv c.H z) := by
  have z' := c.enters n j hz
  have nw := norm_pos_iff.mp (Curve.positive c.d W c.mem)
  have nh := c.coord.regular _ (c.sub z')
  rw [deriv_comp _ (c.word_analytic W _ (c.sub z')).differentiableAt (c.analytic n j z (c.sub hz)).differentiableAt,
    c.residue_exp W z']
  have rule := c.rule n j (c.sub hz)
  calc
    _ = (deriv (product f W) (c.arm n j z) / deriv (product f W) c.o / deriv c.H (c.arm n j z))
          * deriv (product f W) c.o * (deriv c.H (c.arm n j z) * deriv (c.arm n j) z) := by
      field_simp
    _ = _ := by rw [rule]; ring

def lift (p : ℂ) (n : ℕ) (j : A) (W : Word A m) (z : ℂ) :=
  c.main j p z + (c.residue W (c.arm n j z) - c.residue W (c.arm n c.i z))

theorem factor (n : ℕ) (j : A) (W : Word A m) {p : ℂ} (hp : p ∈ Δ) (hz : z ∈ K) :
    Complex.exp (c.lift p n j W z) * deriv (product f W ∘ c.arm n c.i) z =
      deriv (product f W ∘ c.arm n j) z := by
  have live := Complex.exp_ne_zero (c.residue W (c.arm n c.i z))
  have nz := c.nz
  rw [lift,Complex.exp_add,Complex.exp_sub,c.main_exp j hp (c.sub hz),
    c.derivative_factor n c.i W hz,c.derivative_factor n j W hz,c.linear (c.sub hz)]
  field_simp

def observed (p : ℂ) (n : ℕ) (j : A) (T : Word A k) : Step.Planar f K :=
  ⟨fun W => c.lift p n j W ∘ product f T⟩

theorem observed_exp (n : ℕ) (j : A) (W : Word A m) (T : Word A k) {p : ℂ}
    (hp : p ∈ Δ) (hz : z ∈ K) :
    Complex.exp ((c.observed p n j T).signal W z) =
      deriv (product f (Fin.append W (c.choice j n T false))) z /
      deriv (product f (Fin.append W (c.choice j n T true))) z := by
  apply (eq_div_iff (norm_pos_iff.mp (Curve.positive c.d _ hz))).mpr
  have h (i : A) : DifferentiableAt ℂ (product f W ∘ c.arm n i) (product f T z) :=
    (c.word_analytic W _ (c.stays n i (c.sub (Curve.forward c.d T hz)))).differentiableAt.comp _
      (c.analytic n i _ (c.sub (Curve.forward c.d T hz))).differentiableAt
  have g : DifferentiableAt ℂ (product f T) z := c.d.derivative _ _ hz
  rw [product_append,product_append,c.read_choice,c.read_choice,cond_true,cond_false,
    ← comp_assoc,← comp_assoc,deriv_comp _ (h c.i) g,deriv_comp _ (h j) g,← mul_assoc]
  exact congrArg (· * deriv (product f T) z) (c.factor n j W hp (Curve.forward c.d T hz))

end Reference

end CutOverlaps.History.Plane
