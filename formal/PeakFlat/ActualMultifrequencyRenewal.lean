import PeakFlat.ActualFourierLaw
import PeakFlat.TransitMarkovKernel
import Mathlib.Data.Fintype.Sum

/-! The actual similarity-measure Fourier equation for a finite sum of
frequencies, and its exact timed labeled transfer realization. -/
noncomputable section
namespace PeakFlat.ActualMultifrequencyRenewal
open MeasureTheory Measure Set Metric Real Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz PeakFlat.TransitMarkovKernel
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I]

omit [FiniteDimensional ℝ V] [BorelSpace V] [MeasurableSpace V] in
theorem phase_finset_sum (J : Finset ℤ) (v : ℤ→V) (x : V) :
    phase (∑ j∈J,v j) x=∏ j∈J,phase (v j) x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [phase]
  | insert j J hj ih => rw [sum_insert hj,prod_insert hj,phase_add,ih]

def z (ν : Measure V) (J : Finset ℤ) (ω : ℤ→K→V) (n : ℤ) (k : K) :=
    fourier ν (∑ j∈J,ω (j+n) k)

def phaseLabel (J : Finset ℤ) (ω : ℤ→K→V) (b : I→V) (n : ℤ) (k : K) (i : I) :=
    ∏ j∈J,phase (ω (j+n) k) (b i)

theorem multifrequency_renewal (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V) (ν : Measure V)
    [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (J : Finset ℤ) (n : ℤ) (k : K) :
    z ν J ω n k=∑ i,(p i:ℂ)*phaseLabel J ω b n k i*z ν J ω (n-d i) (R i k) := by
  rw [z,fourier_similarity_equation univ p A b ν (fun i _=>hp i) hν]
  refine sum_congr rfl fun i _=>?_
  rw [phase_finset_sum,_root_.map_sum]
  simp only [z,phaseLabel,hω,←add_sub_assoc]

def prob (d : I→ℕ) (p : I→ℝ) : State K d → (I⊕Unit) → ℝ
  | .inl _,.inl i => p i
  | .inl _,.inr _ => 0
  | .inr _,.inl _ => 0
  | .inr _,.inr _ => 1

def next (d : I→ℕ) (R : I→Equiv.Perm K) : State K d → (I⊕Unit) → State K d
  | .inl k,.inl i => launch d R k i
  | .inl k,.inr _ => .inl k
  | .inr t,_ => advance d R t

def label (d : I→ℕ) (J : Finset ℤ) (ω : ℤ→K→V) (b : I→V) (t : ℕ) :
    State K d → (I⊕Unit) → ℂ
  | .inl k,.inl i => phaseLabel J ω b (-(t:ℤ)) k i
  | _,_ => 1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype I] in
theorem label_unit (d : I→ℕ) (J : Finset ℤ) (ω : ℤ→K→V) (b : I→V)
    (t : ℕ) (s : State K d) (i : I⊕Unit) : ‖label d J ω b t s i‖=1 := by
  cases s <;> cases i <;> simp [label,phaseLabel,norm_prod,phase_norm]

theorem labeled_row (d : I→ℕ) (p : I→ℝ) (hp : ∑ i,p i=1) (s : State K d) :
    ∑ e,prob d p s e=1 := by cases s <;> simp [Fintype.sum_sum_type,prob,hp]

omit [Fintype I] in
theorem labeled_nonnegative (d : I→ℕ) (p : I→ℝ) (hp : ∀ i,0≤p i)
    (s : State K d) (i : I⊕Unit) : 0≤prob d p s i := by
  cases s <;> cases i <;> simp [prob,hp]

def timedFourier (ν : Measure V) (J : Finset ℤ) (d : I→ℕ) (R : I→Equiv.Perm K)
    (ω : ℤ→K→V) (t : ℕ) := timed d R (z ν J ω) (-(t:ℤ))

theorem timed_multifrequency_recurrence (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (J : Finset ℤ) (n : ℕ) (s : State K d) :
    timedFourier ν J d R ω n s = ∑ e,(prob d p s e:ℂ)*label d J ω b n s e*
      timedFourier ν J d R ω (n+1) (next d R s e) := by
  cases s with
  | inl k =>
      simp only [Fintype.sum_sum_type,prob,label,next,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero]
      unfold timedFourier
      rw [show -(↑(n+1):ℤ)=-(n:ℤ)-1 by push_cast; ring]
      simp only [timed_launch _ _ _ hd,sub_add_cancel]
      exact multifrequency_renewal p A b ν hp hν d R ω hω J _ _
  | inr t =>
      simp only [Fintype.sum_sum_type,prob,label,next,Complex.ofReal_zero,zero_mul,
        Finset.sum_const_zero,zero_add,Complex.ofReal_one,one_mul,Fintype.sum_unique]
      unfold timedFourier
      rw [timed_advance,show -(↑(n+1):ℤ)+1=-(n:ℤ) by push_cast; ring]

#print axioms timed_multifrequency_recurrence
end PeakFlat.ActualMultifrequencyRenewal
