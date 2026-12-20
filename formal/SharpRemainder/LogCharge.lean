import SharpRemainder.LogAtom

/-! The degree-four part can be recomputed with the final total b
held fixed throughout insertion of individual atoms. -/

noncomputable section
namespace SharpRemainder.LogTail

def charge (b t e f g : ℝ) : ℝ :=
  t*slope4 b - (t^2-2*e)*(1/2+b+3*b^2/2) +
    (t^3-3*t*e+3*f)*(1/3+b) - (t^4-4*t^2*e+2*e^2+4*t*f-4*g)/4

theorem insert_atom (b t e f g x : ℝ) :
    charge b (t+x) (e+x*t) (f+x*e) (g+x*f) =
      charge b t e f g + poly b - poly (b-x) := by
  unfold charge slope4 poly
  ring

theorem diffuse_charge (ζ b : ℝ) :
    charge b ζ (ζ^2/2) (ζ^3/6) (ζ^4/24) = ζ*slope4 b := by
  unfold charge
  ring

theorem total_charge (b e f g : ℝ) :
    charge b b e f g = poly b + e+b*e+f+(b^2*e+2*b*f+g-e^2/2) := by
  unfold charge slope4 poly
  ring

def weight (b t e : ℝ) : ℝ := b*t-t^2+2*e

theorem insert_weight (b t e x : ℝ) :
    weight b (t+x) (e+x*t) = weight b t e+x*(b-x) := by
  unfold weight
  ring

end SharpRemainder.LogTail
