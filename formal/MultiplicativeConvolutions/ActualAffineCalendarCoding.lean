import MultiplicativeConvolutions.DependentCalendarActualCut
import MultiplicativeConvolutions.CodedCylinderDiameters

/-! Exact affine coding at the original, heterogeneous Bernoulli
clock cuts. The calendar fixes the next signed state, while the
consumed word fixes the spatial offset in the original cylinder. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualAffineCalendarCoding

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open scoped Classical BigOperators

variable {I : Type*} {m : I→ℕ} {E : I→Set ℝ}
abbrev Letters (m : I→ℕ) := Flat (fun i=>Fin (m i))

def centeredObserved (C : ∀ i,CodingData (E i) (m i)) (c₀ : State I) (x : Letters m) (i : I) : ℝ :=
  (c₀ i).2*((C i).code (fun j=>x (i,j))-(C i).center)

theorem measurable_centeredObserved (C : ∀ i,CodingData (E i) (m i)) (c₀ : State I) :
    Measurable (centeredObserved C c₀) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_const.mul (((C i).code_measurable.comp
    (measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j))).sub_const _)

def extendCutWord [∀ i,NeZero (m i)] {n : I→ℕ}
    (w : Prefix n (fun i=>Fin (m i))) (i : I) (j : ℕ) : Fin (m i) :=
  if hj : j<n i then w ⟨i,⟨j,hj⟩⟩ else 0

def centerFromWord [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (c₀ : State I)
    {n : I→ℕ} (w : Prefix n (fun i=>Fin (m i))) (i : I) : ℝ :=
  (c₀ i).2*(wordMap (C i).S (n i) (extendCutWord w i) (C i).center-(C i).center)

theorem actual_affine_after_cut [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i))
    (b s : ∀ i,Fin (m i)→ℝ) (h : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    {a : ℝ} (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j)
    (t : ℝ) (c₀ : State I) (x : Letters m) (n : I→ℕ)
    (hn : ∀ i,stateCut s ha hD t c₀ (fun i j=>x (i,j)) i=n i) :
    ∀ i,centeredObserved C c₀ x i = centerFromWord C c₀ (pre n x) i+
      Real.exp (-t)*centeredObserved C (advance s ha hD t c₀ (fun i j=>x (i,j))) (rest n x) i := by
  intro i
  let xi : ℕ→Fin (m i) := fun j=>x (i,j)
  let yi := fun j=>xi (n i+j)
  have he : Real.exp (-t)*Real.exp t=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hW : ∀ j<n i,xi j=extendCutWord (pre n x) i j := by
    intro j hj
    simp only [extendCutWord,dif_pos hj,pre,xi]
  have H : (C i).code xi=wordMap (C i).S (n i) xi (C i).center+
      prefixSlope (s i) xi (n i)*((C i).code yi-(C i).center) :=
    (code_at_prefix (C i) xi (n i)).trans (prefix_affine (C i) (b i) (s i) (h i) xi (n i) _ _)
  unfold centeredObserved centerFromWord
  have hObs : (advance s ha hD t c₀ (fun i j=>x (i,j)) i).2=
      Real.exp t*(c₀ i).2*prefixSlope (s i) xi (n i) := by rw [advance,hn]
  change (c₀ i).2*((C i).code xi-(C i).center)=_+Real.exp (-t)*
    ((advance s ha hD t c₀ (fun i j=>x (i,j)) i).2*((C i).code yi-(C i).center))
  rw [H,hObs,←wordMap_same_prefix (C i) (n i) hW]
  calc
    _ = (c₀ i).2*(wordMap (C i).S (n i) xi (C i).center-(C i).center) +
      (Real.exp (-t)*Real.exp t)*((c₀ i).2*prefixSlope (s i) xi (n i)*((C i).code yi-(C i).center)) := by rw [he]; ring
    _ = _ := by ring

variable {V : I→Type*} [∀ i,MeasurableSpace (V i)]

def nextCalState (e σ : ∀ i,V i→ℝ) {a : ℝ} (ha : 0<a) (hE : ∀ i l,a≤e i l)
    (t : ℝ) (c₀ : State I) (c : Flat V) (i : I) : ℝ×ℝ :=
  let k := calCut e ha hE t (fun i=>(c₀ i).1) c i
  ((c₀ i).1+elapsed (e i) (fun j=>c (i,j)) k-t,
    Real.exp t*(c₀ i).2*(∏ j∈Finset.range k,σ i (c (i,j))))

omit [∀ i,MeasurableSpace (V i)] in
theorem nextCalState_exact (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {a : ℝ} (ha : 0<a)
    (hD : ∀ i j,a≤clockDuration (s i) j) (hE : ∀ i l,a≤e i l)
    (t : ℝ) (c₀ : State I) (c : Flat V) (x : Letters m)
    (hcal : ∀ p : I×ℕ,g p.1 (x p)=c p) :
    advance s ha hD t c₀ (fun i j=>x (i,j)) = nextCalState e σ ha hE t c₀ c := by
  funext i
  have hk : stateCut s ha hD t c₀ (fun i j=>x (i,j)) i=
      calCut e ha hE t (fun i=>(c₀ i).1) c i :=
    firstCut_eq_of_letterwise (clockDuration (s i)) (e i) (fun j=>x (i,j))
      (fun j=>c (i,j)) ha (hD i) (hE i) (fun j=>by rw [hde,hcal (i,j)]) _
  unfold advance nextCalState
  rw [hk]
  apply Prod.ext
  · dsimp only
    have he := elapsed_eq_of_letterwise (clockDuration (s i)) (e i) (fun j=>x (i,j))
      (fun j=>c (i,j)) (fun j=>by rw [hde,hcal (i,j)])
      (calCut e ha hE t (fun i=>(c₀ i).1) c i)
    rw [he]
  · dsimp only [prefixSlope]
    congr 1
    exact Finset.prod_congr rfl fun j _=>by rw [hs,hcal (i,j)]

variable [Countable I] [∀ i,NeZero (m i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

theorem posterior_actual_affine_split (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ)
    (h : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (g : ∀ i,Fin (m i)→V i) (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j))
    {a : ℝ} (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j) (hE : ∀ i l,a≤e i l)
    (t : ℝ) (c₀ : State I) :
    ∀ᵐ c ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1),
      let k := calCut e ha hE t (fun i=>(c₀ i).1) c
      ∀ᵐ x ∂productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c,∀ i,
        centeredObserved C c₀ x i=centerFromWord C c₀ (pre k x) i+
          Real.exp (-t)*centeredObserved C (nextCalState e σ ha hE t c₀ c) (rest k x) i := by
  filter_upwards [posterior_clock_actual_cuts μ g s e hde ha hD hE t c₀,
    posterior_ae_same_calendar (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)] with c hcut hcal
  dsimp only
  filter_upwards [hcut,hcal] with x hcx hl i
  rw [←nextCalState_exact g s e σ hde hs ha hD hE t c₀ c x hl]
  exact actual_affine_after_cut C b s h ha hD t c₀ x _ hcx i

end MultiplicativeConvolutions.ActualAffineCalendarCoding
