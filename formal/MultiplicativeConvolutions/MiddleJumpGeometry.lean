import MultiplicativeConvolutions.CalendarMiddleGeometry
import MultiplicativeConvolutions.ClockMatrixObservations

/-! Matching middle words within the same physical calendar changes the
long prefix by precisely the rescaled change of the middle center. -/
noncomputable section
namespace MultiplicativeConvolutions.MiddleJumpGeometry
open Set
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.CalendarMiddleGeometry
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open scoped Classical BigOperators

variable {I J : Type*} {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*} [∀ i,NeZero (m i)]
  (C : ∀ i,CodingData (E i) (m i)) (g : ∀ i,Fin (m i)→V i)
  (s b : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ)
  (hMap : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

include hMap hs in
theorem middle_center_difference (t n : ℝ) (v : State I) (cal : Flat V) (r : I→ℕ) :
    let k := calCut e hδ hE t (fun i=>(v i).1) cal
    let v₁ := nextCalState e σ hδ hE t v cal
    let cal₁ := rest k cal
    let l := calCut e hδ hE n (fun i=>(v₁ i).1) cal₁
    ∀ (x : Prefix k (fun i=>Fin (m i))) (y y' : Prefix l (fun i=>Fin (m i)))
         (z : Prefix r (fun i=>Fin (m i))),
      prefixMatches g cal x→prefixMatches g cal₁ y→prefixMatches g cal₁ y'→
      ∀ i,
        centerFromWord C v (concatWord k (fun j=>l j+r j) x (concatWord l r y z)) i-
          centerFromWord C v (concatWord k (fun j=>l j+r j) x (concatWord l r y' z)) i=
        Real.exp (-t)*(centerFromWord C v₁ y i-centerFromWord C v₁ y' i) := by
  intro k v₁ cal₁ l x y y' z hx hy hy' i
  rw [center_concat_actual g s b e σ hs hδ hE C hMap t v cal _ x hx (concatWord l r y z) i,
    center_concat_actual g s b e σ hs hδ hE C hMap t v cal _ x hx (concatWord l r y' z) i]
  change _ + Real.exp (-t)*centerFromWord C v₁ (concatWord l r y z) i -
    (_ + Real.exp (-t)*centerFromWord C v₁ (concatWord l r y' z) i) = _
  rw [center_concat_actual g s b e σ hs hδ hE C hMap n v₁ cal₁ _ y hy z i,
    center_concat_actual g s b e σ hs hδ hE C hMap n v₁ cal₁ _ y' hy' z i]
  ring

variable [Fintype I]

include hMap hs in
theorem middle_scaled_projected_difference (P : J→I→ℝ) (t n R : ℝ)
    (v : State I) (cal : Flat V) (r : I→ℕ) :
    let k := calCut e hδ hE t (fun i=>(v i).1) cal
    let v₁ := nextCalState e σ hδ hE t v cal
    let cal₁ := rest k cal
    let l := calCut e hδ hE n (fun i=>(v₁ i).1) cal₁
    ∀ (x : Prefix k (fun i=>Fin (m i))) (y y' : Prefix l (fun i=>Fin (m i)))
         (z : Prefix r (fun i=>Fin (m i))),
      prefixMatches g cal x→prefixMatches g cal₁ y→prefixMatches g cal₁ y'→
      translatedPrefixCenter P C v (n+R) t (concatWord k (fun j=>l j+r j) x (concatWord l r y z))-
        translatedPrefixCenter P C v (n+R) t (concatWord k (fun j=>l j+r j) x (concatWord l r y' z))=
      Real.exp R • (translatedPrefixCenter P C v₁ n 0 y-translatedPrefixCenter P C v₁ n 0 y') := by
  intro k v₁ cal₁ l x y y' z hx hy hy'
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,translatedPrefixCenter,add_zero]
  let A := centerFromWord C v (concatWord k (fun j=>l j+r j) x (concatWord l r y z))
  let A' := centerFromWord C v (concatWord k (fun j=>l j+r j) x (concatWord l r y' z))
  let Y := centerFromWord C v₁ y
  let Y' := centerFromWord C v₁ y'
  have h : ∀ i,A i-A' i=Real.exp (-t)*(Y i-Y' i) :=
    middle_center_difference C g s b e σ hMap hs hδ hE t n v cal r x y y' z hx hy hy'
  change Real.exp (n+R+t)*matrixRead P A j-Real.exp (n+R+t)*matrixRead P A' j=
    Real.exp R*(Real.exp n*matrixRead P Y j-Real.exp n*matrixRead P Y' j)
  have hm : matrixRead P A j-matrixRead P A' j=
      Real.exp (-t)*(matrixRead P Y j-matrixRead P Y' j) := by
    unfold matrixRead
    rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_sub,h,←mul_sub]
    ring
  rw [←mul_sub,hm,←mul_assoc,←Real.exp_add,show n+R+t+(-t)=R+n by ring,Real.exp_add]
  ring

end MultiplicativeConvolutions.MiddleJumpGeometry
