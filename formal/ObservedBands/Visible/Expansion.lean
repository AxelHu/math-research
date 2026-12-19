import ObservedBands.Visible.Grid
import ObservedBands.Visible.Chord

/-! Every packet of the partition is the squared modulus of an
explicit finite Fourier sum with coefficient norm sum one. The
frequencies can be shared by all packets. -/

noncomputable section
namespace Visible
open Real Finset PeakFlat.LowPassSchwartz
open scoped RealInnerProductSpace ComplexConjugate

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
  {N : ℕ}

def vector (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (j : ι → Fin N) :=
  ∑ i, (j i:ℕ) • (τ • b i)
def scalar (k j : ι → Fin N) := ∏ i, wave (j i) (k i)/(N:ℂ)

theorem vector_norm (b : OrthonormalBasis ι ℝ V) {τ : ℝ} (ht : 0<τ)
    (j : ι → Fin N) :
    ‖vector b τ j‖≤Fintype.card ι*((N:ℝ)*τ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, (N:ℝ)*τ := by
      refine sum_le_sum fun i _ => ?_
      rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul,norm_smul,b.norm_eq_one,
        Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg ht.le,mul_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (j i).isLt.le) ht.le
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem phase_nsmul (v x : V) (n : ℕ) : phase (n • v) x = (phase v x)^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [succ_nsmul,phase_add,ih,pow_succ]

theorem vector_phase (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (x : V) (j : ι → Fin N) :
    phase (vector b τ j) x=∏ i, (sample b τ x i)^(j i:ℕ) := by
  classical
  have hh (s : Finset ι) : phase (∑ i∈s, (j i:ℕ) • (τ • b i)) x =
      ∏ i∈s, (sample b τ x i)^(j i:ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp [phase]
    | @insert i s hi ih =>
      rw [sum_insert hi,phase_add,phase_nsmul,ih,prod_insert hi]
      rfl
  exact hh _

variable [DecidableEq ι]

theorem scalar_norm (hN : 0<N) (k : ι → Fin N) : ∑ j, ‖scalar k j‖=1 := by
  have hn (j : ι → Fin N) : ‖scalar k j‖=∏ _ : ι, (1:ℝ)/N := by
    simp only [scalar,norm_prod,norm_div,wave_norm,Complex.norm_natCast]
  simp_rw [hn]
  rw [←Fintype.prod_sum (fun _ (_ : Fin N) => (1:ℝ)/N)]
  refine prod_eq_one fun i _ => ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem packet (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (x : V) (k : ι → Fin N) :
    density (sample b τ x) k =
      ‖∑ j, scalar k j * phase (vector b τ j) x‖^2 := by
  let f (i : ι) (l : Fin N) := wave l (k i)/(N:ℂ) * (sample b τ x i)^(l:ℕ)
  have hf (i : ι) : ∑ l, f i l=coefficient (sample b τ x i) (k i) := by
    unfold f coefficient raw
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  have hw (j : ι → Fin N) : scalar k j * phase (vector b τ j) x=∏ i, f i (j i) := by
    rw [vector_phase,scalar,←prod_mul_distrib]
  simp_rw [hw]
  rw [←Fintype.prod_sum f]
  simp_rw [hf]
  rw [norm_prod,←prod_pow]
  rfl

end Visible
