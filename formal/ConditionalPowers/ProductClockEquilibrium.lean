import ConditionalPowers.RealClockStationary
import Mathlib.Tactic

/-! Products of survival densities are stationary under the actual
finite reversed-prefix branches. The reference measure can be Haar
on the joint clock group, not only a product reference measure. -/
noncomputable section
namespace ConditionalPowers.ProductClockEquilibrium
open MeasureTheory Set Finset RealClockStationary ReverseClockWords
open ClockDensityTransport
open scoped ENNReal

universe u
def ClockWords (A : Type u) : ℕ→Type u
  | 0 => PUnit
  | n+1 => PUnit⊕(A×ClockWords A n)

instance {A : Type u} [Fintype A] (n : ℕ) : Fintype (ClockWords A n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih => change Fintype (PUnit⊕(A×ClockWords A n)); infer_instance

def decode {A : Type u} : ∀ {n},ClockWords A n→List A
  | 0,_ => []
  | _+1,.inl _ => []
  | _+1,.inr (a,w) => a::decode w

theorem sum_clockWords {A : Type u} [Fintype A] {B : Type*} [AddCommMonoid B]
    (n : ℕ) (f : List A→B) :
    (∑ w : ClockWords A n,f (decode w))=foldWords n f := by
  induction n generalizing f with
  | zero => simp [ClockWords,decode,foldWords]
  | succ n ih =>
    change (∑ w : PUnit⊕(A×ClockWords A n),f (decode (n:=n+1) w))=_
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,foldWords]
    simp only [decode,Fintype.sum_unique]
    congr 1
    exact Finset.sum_congr rfl (fun a _=>ih (fun w=>f (a::w)))

theorem prefix_density_incoming_sum {A : Type*} [Fintype A]
    (p d : A→ℝ) (hp₀ : ∀ a,0≤p a) (hp : ∑ a,p a=1)
    {δ : ℝ} (hδ : 0≤δ) (hd : ∀ a,δ≤d a) (n : ℕ) (u t : ℝ)
    (ht : 0≤t) (hn : t<(n+1:ℝ)*δ) :
    (∑ w : ClockWords A (n+1),prefixDensity p d t (decode w) (fromDelay d u t (decode w)))=
      survivalDensity p d u := by
  rw [sum_clockWords (n+1) (fun w=>prefixDensity p d t w (fromDelay d u t w))]
  exact (foldWords_congr _ _ _ (fun w=>shifted_prefix_density p d hp₀ u t ht w)).trans (by
    by_cases H : 0≤u
    · simp only [H,if_true]
      rw [foldWords_ofReal _ _ (fun w=>incoming_nonneg p d hp₀ _ _ w),
        incoming_words_stationary p d hp hδ hd n u t ht hn,survivalDensity,if_pos H]
    · simp only [H,if_false,foldWords_zero,survivalDensity])

variable {J S : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace S]
variable {A : J→Type u} [∀ j,Fintype (A j)]

/-- On the joint clock group, each actual fixed reversed-word
translation preserves reference mass. Their sum weighted at the
source by the survival densities reproduces the same density at
the target, for arbitrary real positive durations. -/
theorem product_clock_stationary
    (m : Measure S) (delay : J→S→ℝ) (hDelay : ∀ j,Measurable (delay j))
    (p d : ∀ j,A j→ℝ) (hp₀ : ∀ j a,0≤p j a) (hp : ∀ j,∑ a,p j a=1)
    (δ : J→ℝ) (hδ : ∀ j,0≤δ j) (hd : ∀ j a,δ j≤d j a)
    (n : J→ℕ) (t : J→ℝ) (ht : ∀ j,0≤t j) (hn : ∀ j,t j<(n j+1:ℝ)*δ j)
    (T : (∀ j,ClockWords (A j) (n j+1))→S≃ᵐ S)
    (hT : ∀ w,MeasurePreserving (T w) m m)
    (hBack : ∀ w x j, delay j ((T w).symm x)=fromDelay (d j) (delay j x) (t j) (decode (w j))) :
    (∑ w,Measure.map (T w)
      (m.withDensity (fun x=>∏ j,prefixDensity (p j) (d j) (t j) (decode (w j)) (delay j x))))=
      m.withDensity (fun x=>∏ j,survivalDensity (p j) (d j) (delay j x)) := by
  classical
  let ρ (w : ∀ j,ClockWords (A j) (n j+1)) (x : S) :=
    ∏ j,prefixDensity (p j) (d j) (t j) (decode (w j)) (delay j x)
  have hρ (w : ∀ j,ClockWords (A j) (n j+1)) : Measurable (ρ w) :=
    Finset.measurable_prod _ (fun j _=>
      (prefixDensity_measurable (p j) (d j) (t j) (decode (w j))).comp (hDelay j))
  let D (x : S) := ∏ j,survivalDensity (p j) (d j) (delay j x)
  change (∑ w,Measure.map (T w) (m.withDensity (ρ w)))=m.withDensity D
  have hIn (x : S) : (∑ w,(1:ℝ≥0∞)*ρ w ((T w).symm x))=D x := by
    simp only [one_mul,ρ,hBack]
    rw [← Fintype.prod_sum (κ:=fun j=>ClockWords (A j) (n j+1))
      (fun j w=>prefixDensity (p j) (d j) (t j) (decode w)
        (fromDelay (d j) (delay j x) (t j) (decode w)))]
    exact Finset.prod_congr rfl (fun j _=>prefix_density_incoming_sum (p j) (d j)
      (hp₀ j) (hp j) (hδ j) (hd j) (n j) (delay j x) (t j) (ht j) (hn j))
  simpa only [one_smul] using clock_density_stationary m T hT (fun _=>1) ρ hρ D hIn

/-- For a right-invariant reference measure, the required clock
transports are the actual right translations. The delay components
only need to be additive along the group operation. -/
theorem right_invariant_clock_stationary [Group S] [MeasurableMul S]
    (m : Measure S) [m.IsMulRightInvariant] (delay : J→S→ℝ) (hDelay : ∀ j,Measurable (delay j))
    (hAdd : ∀ j x y,delay j (x*y)=delay j x+delay j y)
    (p d : ∀ j,A j→ℝ) (hp₀ : ∀ j a,0≤p j a) (hp : ∀ j,∑ a,p j a=1)
    (δ : J→ℝ) (hδ : ∀ j,0≤δ j) (hd : ∀ j a,δ j≤d j a)
    (n : J→ℕ) (t : J→ℝ) (ht : ∀ j,0≤t j) (hn : ∀ j,t j<(n j+1:ℝ)*δ j)
    (shift : (∀ j,ClockWords (A j) (n j+1))→S)
    (hShift : ∀ w j,delay j (shift w)=duration (d j) (decode (w j))-t j) :
    (∑ w,Measure.map (MeasurableEquiv.mulRight (shift w))
      (m.withDensity (fun x=>∏ j,prefixDensity (p j) (d j) (t j) (decode (w j)) (delay j x))))=
      m.withDensity (fun x=>∏ j,survivalDensity (p j) (d j) (delay j x)) := by
  apply product_clock_stationary m delay hDelay p d hp₀ hp δ hδ hd n t ht hn
    (fun w=>MeasurableEquiv.mulRight (shift w)) (fun w=>measurePreserving_mul_right m (shift w))
  intro w x j
  have h0 : delay j 1=0 := by have H := hAdd j 1 1; simp only [one_mul] at H; linarith
  have hInv : delay j (shift w)⁻¹= -delay j (shift w) := by
    have H := hAdd j (shift w) (shift w)⁻¹
    rw [mul_inv_cancel,h0] at H
    linarith only [H]
  rw [MeasurableEquiv.symm_mulRight]
  change delay j (x*(shift w)⁻¹)=_
  rw [hAdd,hInv,hShift,fromDelay]
  ring

#print axioms sum_clockWords
#print axioms prefix_density_incoming_sum
#print axioms product_clock_stationary
#print axioms right_invariant_clock_stationary
end ConditionalPowers.ProductClockEquilibrium
