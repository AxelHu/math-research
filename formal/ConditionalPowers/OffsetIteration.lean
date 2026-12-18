import ConditionalPowers.Backward
import ConditionalPowers.Offsets
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The Gaussian backward iteration at one fixed offset, imposed on
the actual path probabilities before removing the terminal weights.
A successful path may select a favorable offset only after it ends. -/
noncomputable section
namespace ConditionalPowers.OffsetIteration
open Finset Real
variable {I : Type*} [Fintype I]

theorem offset_event_bound (K : ℕ→I→I→ℝ) (p : ℕ→I→ℝ) (V : ℕ→I→ℝ)
    (good : ℕ→I→Bool) (cnt : ℕ→I→ℕ) (C θ : ℝ)
    (hC : 0≤C) (hθ : 0<θ) (hθ1 : θ≤1)
    (hp : ∀ n i,0≤p n i) (hV : ∀ n i,0≤V n i)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (h0 : ∀ i,cnt 0 i=0)
    (hcnt : ∀ n i j,K n i j≠0 → cnt (n+1) j=cnt n i+(if good n i then 1 else 0))
    (hstep : ∀ n i,∑ j,K n i j*V (n+1) j≤
      C*(if good n i then θ else 1)*V n i)
    (hinit : ∑ i,p 0 i*V 0 i≤1) (n m : ℕ)
    (L : I→ℝ) (hL : ∀ i,L i≤C*V n i) :
    (∑ i with m≤cnt n i,p n i*L i)≤C^(n+1)*θ^m := by
  classical
  let Q (k : ℕ) (i : I) := p k i/θ^(cnt k i)
  let g (k : ℕ) (i : I) := if good k i then θ else 1
  have hQ (k : ℕ) (i : I) : 0≤Q k i := div_nonneg (hp k i) (by positivity)
  have hg (k : ℕ) (i : I) : 0<g k i := by dsimp only [g]; split <;> positivity
  have hQrec (k : ℕ) (j : I) : Q (k+1) j=∑ i,Q k i/g k i*K k i j := by
    unfold Q
    rw [hrec,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hK : K k i j=0
    · simp [hK]
    · rw [hcnt k i j hK,pow_add]
      have H : θ^(if good k i then 1 else 0)=g k i := by
        unfold g
        split <;> simp
      rw [H]
      field_simp [(pow_pos hθ _).ne',(hg k i).ne']
  have H := tilt_iterate K Q V g hC hQ hg hQrec hstep n
  have hR : ∑ i,Q n i*V n i≤C^n := by
    refine H.trans ?_
    have he (i : I) : Q 0 i=p 0 i := by simp [Q,h0]
    simp only [he]
    exact mul_le_of_le_one_right (pow_nonneg hC _) hinit
  have hh (i : I) (hi : i∈univ.filter (fun j=>m≤cnt n j)) :
      p n i≤θ^m*Q n i := by
    have ht : θ^(cnt n i)≤θ^m :=
      pow_le_pow_of_le_one hθ.le hθ1 (mem_filter.mp hi).2
    calc
      _ = θ^(cnt n i)*Q n i := by unfold Q; field_simp [(pow_pos hθ _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (hQ n i)
  have hLast (i : I) (_ : i∈univ.filter (fun j=>m≤cnt n j)) :
      p n i*L i≤p n i*(C*V n i) := mul_le_mul_of_nonneg_left (hL i) (hp n i)
  have HF := retained_mass (p n) (Q n) (V n) (fun i=>p n i*L i)
    (univ.filter (fun j=>m≤cnt n j)) (hQ n) (hV n)
    (pow_nonneg hθ.le m) hC hh hLast hR
  exact HF.trans_eq (by rw [pow_succ]; ring)

end ConditionalPowers.OffsetIteration
