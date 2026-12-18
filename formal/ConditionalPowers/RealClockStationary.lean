import ConditionalPowers.ClockDensityTransport
import ConditionalPowers.ReverseClockWords
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic

/-! One real-duration arm: the stopped weighting and the transported
unconsumed delay give exactly the same survival density. The base
measure may be any measure invariant under the clock translations. -/
noncomputable section
namespace ConditionalPowers.RealClockStationary
open MeasureTheory Set Finset ReverseClockWords MultiplicativeConvolutions
open ClockDensityTransport
open scoped ENNReal

variable {A S B : Type*} [Fintype A] [MeasurableSpace S] [AddCommMonoid B]

def foldWords : ℕ→(List A→B)→B
  | 0,f => f []
  | n+1,f => f []+∑ a,foldWords n (fun w=>f (a::w))

theorem foldWords_congr (n : ℕ) (f g : List A→B) (h : ∀ w,f w=g w) :
    foldWords n f=foldWords n g := by
  have E : f=g := funext h
  rw [E]

theorem foldWords_real (n : ℕ) (f : List A→ℝ) : foldWords n f=treeSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [foldWords,treeSum]
    simp only [ih]

theorem foldWords_zero (n : ℕ) : foldWords (A:=A) (B:=B) n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [foldWords,ih]

theorem treeSum_nonneg (n : ℕ) (f : List A→ℝ) (h : ∀ w,0≤f w) : 0≤treeSum n f := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    rw [treeSum]
    exact add_nonneg (h []) (Finset.sum_nonneg (fun a _=>ih _ (fun w=>h (a::w))))

theorem foldWords_ofReal (n : ℕ) (f : List A→ℝ) (h : ∀ w,0≤f w) :
    foldWords n (fun w=>ENNReal.ofReal (f w))=ENNReal.ofReal (treeSum n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    set Q := fun a=>treeSum n (fun w=>f (a::w))
    have hQ (a : A) : 0≤Q a := treeSum_nonneg _ _ (fun w=>h (a::w))
    rw [foldWords,treeSum,ENNReal.ofReal_add (h []) (Finset.sum_nonneg (fun a _=>hQ a))]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _=>hQ a)]
    exact Finset.sum_congr rfl (fun a _=>ih _ (fun w=>h (a::w)))

theorem foldWords_density (m : Measure S) (n : ℕ)
    (ρ : List A→S→ℝ≥0∞) (hρ : ∀ w,Measurable (ρ w)) :
    foldWords n (fun w=>m.withDensity (ρ w))=
      m.withDensity (fun x=>foldWords n (fun w=>ρ w x)) := by
  classical
  have hM (k : ℕ) (R : List A→S→ℝ≥0∞) (h : ∀ w,Measurable (R w)) :
      Measurable (fun x=>foldWords k (fun w=>R w x)) := by
    induction k generalizing R with
    | zero => exact h []
    | succ k ih =>
      exact (h []).add (Finset.measurable_sum _ (fun a _=>ih _ (fun w=>h (a::w))))
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
    ext V hV
    simp only [foldWords,Measure.add_apply,Measure.finset_sum_apply,ih _ (fun w=>hρ (List.cons _ w)),
      withDensity_apply _ hV]
    rw [lintegral_add_left (hρ [])]
    rw [lintegral_finset_sum _ (fun a _=>hM n (fun w=>ρ (a::w)) (fun w=>hρ (a::w)))]

/-- Real start-delay condition for a reversed word. Its first
letter, if any, is the last letter consumed by the forward stop. -/
def sourceTest (d : A→ℝ) (t v : ℝ) : List A→Prop
  | [] => t≤v
  | a::w => v+duration d w<t ∧ t≤v+duration d (a::w)

omit [Fintype A] in
theorem sourceTest_measurable (d : A→ℝ) (t : ℝ) (w : List A) :
    MeasurableSet {v : ℝ | sourceTest d t v w} := by
  cases w with
  | nil => exact measurableSet_Ici
  | cons a w =>
    exact (measurableSet_lt (measurable_id.add measurable_const) measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))

theorem survive_nonneg (p d : A→ℝ) (hp : ∀ a,0≤p a) (v : ℝ) :
    0≤survive p d v := Finset.sum_nonneg (fun a _=>by split <;> simp [hp])

omit [Fintype A] in
theorem prior_nonneg (p : A→ℝ) (hp : ∀ a,0≤p a) (w : List A) :
    0≤prior p w := by
  induction w with
  | nil => simp [prior]
  | cons a w ih => exact mul_nonneg (hp a) ih

theorem incoming_nonneg (p d : A→ℝ) (hp : ∀ a,0≤p a) (u t : ℝ) (w : List A) :
    0 ≤ incomingWord p d u t w := by
  cases w with
  | nil => exact survive_nonneg p d hp _
  | cons a w =>
    change 0 ≤ (if u<d a ∧ d a+duration d w≤u+t then
      prior p (a::w)*survive p d (fromDelay d u t (a::w)) else 0)
    split
    · exact mul_nonneg (prior_nonneg p hp _) (survive_nonneg p d hp _)
    · exact le_rfl

def survivalDensity (p d : A→ℝ) (v : ℝ) : ℝ≥0∞ :=
  if 0≤v then ENNReal.ofReal (survive p d v) else 0

def prefixDensity (p d : A→ℝ) (t : ℝ) (w : List A) (v : ℝ) : ℝ≥0∞ :=
  by classical exact if sourceTest d t v w then ENNReal.ofReal (prior p w)*survivalDensity p d v else 0

theorem survivalDensity_measurable (p d : A→ℝ) : Measurable (survivalDensity p d) := by
  have H (a : A) : Measurable (fun v : ℝ=>if v<d a then p a else 0) := by
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ (fun a _=>H a))) measurable_const

theorem prefixDensity_measurable (p d : A→ℝ) (t : ℝ) (w : List A) :
    Measurable (prefixDensity p d t w) :=
  Measurable.ite (sourceTest_measurable d t w)
    (measurable_const.mul (survivalDensity_measurable p d)) measurable_const

theorem shifted_prefix_density (p d : A→ℝ) (hp : ∀ a,0≤p a) (u t : ℝ) (ht : 0≤t)
    (w : List A) :
    prefixDensity p d t w (fromDelay d u t w)=
      if 0≤u then ENNReal.ofReal (incomingWord p d u t w) else 0 := by
  classical
  cases w with
  | nil =>
    by_cases hu : 0≤u
    · have H : 0≤u+t := add_nonneg hu ht
      have ht' : t≤u+t := by linarith
      simp [prefixDensity,sourceTest,fromDelay,duration,prior,survivalDensity,incomingWord,hu,H,ht']
    · have ht' : ¬t≤u+t := by linarith
      simp [prefixDensity,sourceTest,fromDelay,duration,hu,ht']
  | cons a w =>
    by_cases hu : 0≤u
    · have hS := incoming_support_iff d u t a w hu
      by_cases h : u<d a ∧ d a+duration d w≤u+t
      · obtain ⟨h₁,h₂,h₃⟩ := hS.mp h
        simp [prefixDensity,sourceTest,survivalDensity,incomingWord,h,hu,h₁,h₂,h₃,
          ENNReal.ofReal_mul (prior_nonneg p hp _)]
      · have hS' := hS.not.mp h
        by_cases h₁ : 0≤fromDelay d u t (a::w)
        · have h₂ : ¬sourceTest d t (fromDelay d u t (a::w)) (a::w) :=
            fun hf=>hS' ⟨h₁,hf.1,hf.2⟩
          simp [prefixDensity,incomingWord,hu,h,h₂]
        · simp [prefixDensity,survivalDensity,incomingWord,hu,h,h₁]
    · have hS : ¬sourceTest d t (fromDelay d u t (a::w)) (a::w) := by
        intro H
        have hh := H.2
        change t≤u+t-duration d (a::w)+duration d (a::w) at hh
        linarith
      simp [prefixDensity,hu,hS]

set_option maxHeartbeats 1000000 in
theorem real_clock_stationary
    (m : Measure S) (delay : S→ℝ) (hDelay : Measurable delay)
    (T : List A→S≃ᵐ S) (hT : ∀ w,MeasurePreserving (T w) m m)
    (p d : A→ℝ) (hp₀ : ∀ a,0≤p a) (hp : ∑ a,p a=1)
    {δ : ℝ} (hδ : 0≤δ) (hd : ∀ a,δ≤d a) (n : ℕ) (t : ℝ)
    (ht : 0≤t) (hn : t<(n+1:ℝ)*δ)
    (hBack : ∀ w x,delay ((T w).symm x)=fromDelay d (delay x) t w) :
    foldWords (n+1) (fun w=>Measure.map (T w) (m.withDensity (prefixDensity p d t w∘delay)))=
      m.withDensity (survivalDensity p d∘delay) := by
  let ρ (w : List A) (x : S) := prefixDensity p d t w (delay ((T w).symm x))
  have hρ (w : List A) : Measurable (ρ w) :=
    (prefixDensity_measurable p d t w).comp (hDelay.comp (T w).symm.measurable)
  have hD (x : S) : foldWords (n+1) (fun w=>ρ w x)=survivalDensity p d (delay x) := by
    have he (w : List A) : ρ w x=
        if 0≤delay x then ENNReal.ofReal (incomingWord p d (delay x) t w) else 0 := by
      dsimp only [ρ]
      rw [hBack]
      exact shifted_prefix_density p d hp₀ _ _ ht _
    by_cases H : 0≤delay x
    · have hFor (w : List A) : ρ w x=ENNReal.ofReal (incomingWord p d (delay x) t w) :=
        (he w).trans (if_pos H)
      calc
        _ = foldWords (n+1) (fun w=>ENNReal.ofReal (incomingWord p d (delay x) t w)) :=
          foldWords_congr _ _ _ hFor
        _ = ENNReal.ofReal (treeSum (n+1) (incomingWord p d (delay x) t)) :=
          foldWords_ofReal _ _ (fun w=>incoming_nonneg p d hp₀ _ _ w)
        _ = _ := by rw [incoming_words_stationary p d hp hδ hd n (delay x) t ht hn,
          survivalDensity,if_pos H]
    · have hFor (w : List A) : ρ w x=0 := (he w).trans (if_neg H)
      calc
        _ = foldWords (A:=A) (B:=ℝ≥0∞) (n+1) (fun _=>0) := foldWords_congr _ _ _ hFor
        _ = 0 := foldWords_zero _
        _ = _ := (show survivalDensity p d (delay x)=0 by rw [survivalDensity,if_neg H]).symm
  have hMove (w : List A) :
      Measure.map (T w) (m.withDensity (prefixDensity p d t w∘delay))=m.withDensity (ρ w) :=
    transport_density m (T w) (hT w) _ ((prefixDensity_measurable p d t w).comp hDelay)
  rw [foldWords_congr _ _ _ hMove,foldWords_density m _ ρ hρ]
  exact congrArg m.withDensity (funext hD)

#print axioms shifted_prefix_density
#print axioms real_clock_stationary
end ConditionalPowers.RealClockStationary
