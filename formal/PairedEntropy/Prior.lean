import PairedEntropy.Volume
import PairedEntropy.Inputs

/-! Derive the spatial terminal tail from a Frostman numerator, total near volume and the far observation tail. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω F I : Type*} [Fintype Ω] [Fintype F]

/-- In discretized observations, w may be taken as the reference pin mass
times the output mesh. The near box may be enlarged by a fixed constant. -/
structure Observation (μ : Law Ω) (E : Ω → Prop) (f : Ω → F) (g : Ω → I)
    (l m : ℕ) (n b s η R a M : ℝ) where
  near : Finset F
  weight : F → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∀ x, 0 < μ.w x → E x → f x ∈ near →
    μ.massAt g x ≤ exp (R-s*(((l:ℝ)+4)*(m*b))) * weight (f x)
  volume : nearVolume near weight ≤ (M/2)*exp ((1+η/2)*n)
  far : μ.mass (fun x => f x ∉ near) ≤ (M/2)*exp (-a*(m*b))

theorem observed_tail {μ : Law Ω} {E : Ω → Prop} {f : Ω → F} {g : Ω → I}
    {l m : ℕ} {n b s η R a M : ℝ} (W : Observation μ E f g l m n b s η R a M)
    (hg : Refines f g) (hw : Clock l m n b) (ha : 0 < a) (ha' : a ≤ η/2) (hM : 0 ≤ M) :
    μ.mass (over μ E f g (spatialGain l m n b s η R)) ≤ allowance m b a M := by
  have hY : (m:ℝ)*b ≤ n := by
    have h : 1 ≤ (l:ℝ)+4 := by linarith [Nat.cast_nonneg (α:=ℝ) l]
    exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hw.step.le) h).trans hw.full
  have hn := (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hw.step.le).trans hY
  have h₁ := mul_le_mul_of_nonneg_left hY ha.le
  have h₂ := mul_le_mul_of_nonneg_right ha' hn
  let c := (1+η)*n
  have he : -spatialGain l m n b s η R-c = R-s*(((l:ℝ)+4)*(m*b)) := by
    unfold spatialGain c
    ring
  apply (density_transfer μ f E g hg W.near W.weight (c:=c)
    W.nonneg (by rw [he];exact W.mass) W.far).trans
  have hh : exp (-c)*nearVolume W.near W.weight ≤ (M/2)*exp (-a*(m*b)) := by
    apply (mul_le_mul_of_nonneg_left W.volume (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    unfold c
    linarith only [h₁,h₂]
  unfold allowance
  linarith only [hh]

end PairedEntropy
