import ObservedBands.ShiftEnergy.Linear

/-! Normalized Fourier integral in one entire cell with a genuinely
affine family. There are no regularity or energy hypotheses on the
amplitudes of the tail. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric PeakFlat.ActualFourierLaw
universe u v w
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {I : Type u} [Fintype I] {Ω : Type v}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure V} [IsFiniteMeasure ν]
  {σ : Measure X} {S : Set X} {A B J H C D P Q M k δ γ τ ρ W R : ℝ} {N : ℕ}

def affineWave (ν : Measure V) (T : I → V →L[ℝ] Y)
    (F : I → X →L[ℝ] (V →L[ℝ] Y)) (M : ℝ) (x₀ : X) (j : Ω → Y)
    (a : I → Ω → ℂ) (t : Ω) (i : I) (x : X) :=
  a i t*fourier ν ((T i+(M^2)⁻¹ • F i (x-x₀)).adjoint (j t))

def loss (d : ℕ) (W ρ H P D : ℝ) := (1+W*ρ)^2*H*(P*ρ^d*D)

theorem affine_cell {w : I → ℝ} {ξ : Ω → I → X} {x₀ : X}
    {T : I → V →L[ℝ] Y} {F : I → X →L[ℝ] (V →L[ℝ] Y)}
    {a : I → Ω → ℂ} {j : Ω → Y}
    (hcell : CellEstimate.{u,v} σ S M k δ γ τ C)
    (hh : Uniform.{v} (closedBall (0:V) (W*ρ*R)) Q H) (hp : PairConstant.{w} Y P)
    (hH : 0≤H) (hP : 0≤P) (hW : 0≤W) (hM : 0<M) (hρ : 1≤ρ)
    (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hr : ∀ x∈S, ‖x-x₀‖≤R)
    (hA : 0≤A) (hB : 0≤B) (hJ : 0≤J) (hD : 0≤D) (hn : (N:ℝ)≤J*M^γ)
    (hw : ∀ i, 0≤w i) (ht : ∑ i, w i≤A*M^(-k+τ))
    (hz : ∀ t, Transverse w (ξ t) M⁻¹ (B*M^(-k-3*δ)) N)
    (hξ : ∀ t i l, ‖ξ t i-ξ t l‖≤C*M)
    (hj : Band μ j (ρ*M^2)) (hy : ∀ t, ‖j t‖≤ρ*M^2)
    (hT : ∀ i, Tail ν (T i) M τ D)
    (ha : ∀ i t, ‖a i t‖≤1) (hF : ∀ i, ‖F i‖≤W) :
    M^k*energy σ μ w ξ (affineWave ν T F M x₀ j a) ≤
      bound A B J (loss (Module.finrank ℝ Y) W ρ H P D)*(∑ i, w i)*M^(-τ) := by
  have hrho := zero_lt_one.trans_le hρ
  have he (i : I) := sample_energy hp hP hM hρ hj (hT i)
  have hu (i : I) (t : Ω) := move_displacement hM hrho.le (hF i) (hy t) hr
  let L := fun i t => (T i).adjoint (j t)
  have hl (i : I) : Measurable (L i) := (T i).adjoint.continuous.measurable.comp hj.1
  have h := shifted_cell (a:=fun i t _ => a i t) (D:=P*ρ^Module.finrank ℝ Y*D)
    hcell hh hH hs hA hB hJ (by positivity) (mul_nonneg hW hrho.le) hn hw ht hz hξ
    hl he (fun i t => constant_amp (ha i t)) hu
  rw [one_mul] at h
  have eq : affineWave ν T F M x₀ j a =
      wave ν L (fun i t _ => a i t) (fun i t => move M (F i) x₀ (j t)) := by
    funext t i x
    simp only [affineWave,wave,joint_map,L]
  rw [eq]
  exact h

end ShiftEnergy
