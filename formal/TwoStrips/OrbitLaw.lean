import TwoStrips.Lifts
import Mathlib.Algebra.Order.Round

/-!
# Finite laws on a fixed rational layer

A finite index set may label any collection of representatives. No
uniformity of the weights, distinctness or single orbit is required.
Invariance is tested against all real functions on the circle.
-/

namespace TwoStrips
noncomputable section

def centered (x : ℝ) : ℝ := x - round x
def sqDist (x : ℝ) : ℝ := centered x ^ 2
def CircleFunction (f : ℝ → ℝ) : Prop :=
  ∀ x y, IntegralReal (x-y) → f x = f y

theorem centered_circle : CircleFunction centered := by
  rintro x y ⟨n,hn⟩
  rw [show x = y+(n : ℝ) by linarith]
  unfold centered
  rw [round_add_intCast, Int.cast_add]
  ring

theorem abs_centered (x : ℝ) : |centered x| ≤ 1/2 := abs_sub_round x

theorem centered_le_abs (x : ℝ) : |centered x| ≤ |x| := by
  rcases le_or_gt (1/2 : ℝ) |x| with h|h
  · exact (abs_centered x).trans h
  · have hz : round x = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩
    simp [centered, hz]

theorem abs_centered_of_residue {x y : ℝ} (h : IntegralReal (x-y)) :
    |centered x| ≤ |y| := by rw [centered_circle _ _ h]; exact centered_le_abs y

theorem abs_centered_neg_le (x : ℝ) : |centered (-x)| ≤ |centered x| := by
  rw [← abs_neg (centered x)]
  exact abs_centered_of_residue ⟨-round x, by unfold centered; push_cast; ring⟩

theorem abs_centered_neg (x : ℝ) : |centered (-x)| = |centered x| :=
  le_antisymm (abs_centered_neg_le x) (by simpa using abs_centered_neg_le (-x))

theorem sqDist_neg (x : ℝ) : sqDist (-x) = sqDist x := by
  rw [sqDist, sqDist, ← sq_abs, abs_centered_neg, sq_abs]

theorem sqDist_circle : CircleFunction sqDist := by
  intro x y h
  unfold sqDist
  rw [centered_circle _ _ h]

theorem sqDist_le (x : ℝ) : sqDist x ≤ 1/4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_centered x) 2
  rw [sq_abs] at h
  unfold sqDist
  linarith

theorem sqDist_add (x y : ℝ) : sqDist (x+y) ≤ 2*(sqDist x + sqDist y) := by
  have h : IntegralReal ((x+y) - (centered x + centered y)) :=
    ⟨round x + round y, by unfold centered; push_cast; ring⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_centered_of_residue h) 2
  rw [sq_abs, sq_abs] at hh
  unfold sqDist
  nlinarith [sq_nonneg (centered x - centered y)]

theorem CircleFunction.scale {f : ℝ → ℝ} (hf : CircleFunction f) (u : ℤ) :
    CircleFunction (fun x => f (u*x)) := by
  rintro x y ⟨n,hn⟩
  apply hf
  exact ⟨u*n, by rw [Int.cast_mul, ← hn]; ring⟩

variable {Ω : Type} [Fintype Ω] {P Q d : ℕ}

def HasOrder (d : ℕ) (x : ℝ) : Prop :=
  ∀ u : ℤ, IntegralReal ((u : ℝ)*x) ↔ (d : ℤ) ∣ u

structure OrbitLaw (P Q d : ℕ) (Ω : Type) [Fintype Ω] where
  point : Ω → ℝ
  mass : Ω → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  order : ∀ i, HasOrder d (point i)
  invP : ∀ f, CircleFunction f →
    (∑ i, mass i * f (P * point i)) = ∑ i, mass i * f (point i)
  invQ : ∀ f, CircleFunction f →
    (∑ i, mass i * f (Q * point i)) = ∑ i, mass i * f (point i)

namespace OrbitLaw

variable (μ : OrbitLaw P Q d Ω)

def mean (f : ℝ → ℝ) : ℝ := ∑ i, μ.mass i * f (μ.point i)

def energy : ℝ := μ.mean sqDist

def imageEnergy (u : ℤ) : ℝ := μ.mean (fun x => sqDist (u*x))

theorem mean_mono {f g : ℝ → ℝ} (h : ∀ x, HasOrder d x → f x ≤ g x) :
    μ.mean f ≤ μ.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (μ.order i)) (μ.nonneg i)

theorem mean_const (c : ℝ) : μ.mean (fun _ => c) = c := by
  unfold mean
  rw [← Finset.sum_mul, μ.total, one_mul]

theorem mean_add (f g : ℝ → ℝ) :
    μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_smul (c : ℝ) (f : ℝ → ℝ) :
    μ.mean (fun x => c * f x) = c * μ.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]

theorem mean_sum {I : Type} (s : Finset I) (f : I → ℝ → ℝ) :
    μ.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_P {f : ℝ → ℝ} (hf : CircleFunction f) (n : ℕ) :
    μ.mean (fun x => f ((P : ℝ)^n*x)) = μ.mean f := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := fun x : ℝ => f ((P : ℝ)^n*x)
    have hg : CircleFunction g := by simpa [g] using hf.scale ((P : ℤ)^n)
    simpa only [g, pow_succ, mul_assoc] using
      (show μ.mean (fun x => g (P*x)) = μ.mean g from μ.invP g hg).trans ih

theorem mean_Q {f : ℝ → ℝ} (hf : CircleFunction f) (n : ℕ) :
    μ.mean (fun x => f ((Q : ℝ)^n*x)) = μ.mean f := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := fun x : ℝ => f ((Q : ℝ)^n*x)
    have hg : CircleFunction g := by simpa [g] using hf.scale ((Q : ℤ)^n)
    simpa only [g, pow_succ, mul_assoc] using
      (show μ.mean (fun x => g (Q*x)) = μ.mean g from μ.invQ g hg).trans ih

theorem image_neg (u : ℤ) : μ.imageEnergy (-u) = μ.imageEnergy u := by
  simp [imageEnergy, neg_mul, sqDist_neg]

theorem image_one : μ.imageEnergy 1 = μ.energy := by simp [imageEnergy, energy]

theorem image_grid (u : ℤ) :
    μ.imageEnergy (((P : ℤ)+1)*u) ≤ 4*μ.imageEnergy u := by
  have h : μ.imageEnergy (((P : ℤ)+1)*u) ≤
      μ.mean (fun x => 2*(sqDist (u*(P*x)) + sqDist (u*x))) := by
    apply μ.mean_mono
    intro x _
    change sqDist _ ≤ _
    rw [show ((((P : ℤ)+1)*u : ℤ) : ℝ)*x = u*(P*x)+u*x by push_cast; ring]
    exact sqDist_add _ _
  have hP : μ.mean (fun x => sqDist (u*(P*x))) = μ.imageEnergy u :=
    μ.invP _ (sqDist_circle.scale u)
  rw [μ.mean_smul 2 (fun x => sqDist (u*(P*x)) + sqDist (u*x)),
    μ.mean_add (fun x => sqDist (u*(P*x))) (fun x => sqDist (u*x)), hP] at h
  unfold imageEnergy at *
  linarith

end OrbitLaw
end
end TwoStrips
