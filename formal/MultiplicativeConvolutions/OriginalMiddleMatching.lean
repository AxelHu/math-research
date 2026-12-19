import MultiplicativeConvolutions.MeasurableMaximalExchange
import MultiplicativeConvolutions.ConcatenatedPrefixProduct
import MultiplicativeConvolutions.HaarCalendarJumpScore

/-! The finite, equal-positive-weight matching is selected measurably and
its endpoints cover the allowed annulus edges. No grid shift is used. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalMiddleMatching
open MeasureTheory ProbabilityTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.MeasurableMaximalExchange
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

omit [∀ i,NeZero (m i)] in
theorem measurable_stoppedPrefixWeight (k : I→ℕ) (u : Prefix k (fun i=>Fin (m i))) :
    Measurable (fun cal=>stoppedPrefixWeight μ g k cal u) := by
  simp_rw [stoppedPrefixWeight_product_atoms]
  apply Finset.measurable_prod
  intro j _
  exact (measurable_of_countable (fun c=>(atomKernel (μ j.1) (g j.1) c {u j}).toReal)).comp
    (measurable_pi_apply (j.1,j.2.val))

omit [Fintype J] in
theorem measurable_translatedPrefixCenter (n : ℝ) (k : I→ℕ)
    (x : Prefix k (fun i=>Fin (m i))) :
    Measurable (fun v=>translatedPrefixCenter P C v n 0 x) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul ((measurable_snd.comp (measurable_pi_apply i)).mul_const _)

def middleGraph (n d r : ℝ) (k : I→ℕ) (v : State I) (cal : Flat V)
    (x y : Prefix k (fun i=>Fin (m i))) : Bool :=
  decide (0<stoppedPrefixWeight μ g k cal x ∧
    stoppedPrefixWeight μ g k cal x=stoppedPrefixWeight μ g k cal y ∧
    translatedPrefixCenter P C v n 0 x-translatedPrefixCenter P C v n 0 y∈boxAnnulus d r)

omit [Fintype J] in
theorem middleGraph_symm (n d r : ℝ) (k : I→ℕ) (v : State I) (cal : Flat V)
    (x y : Prefix k (fun i=>Fin (m i))) :
    middleGraph P C μ g n d r k v cal x y=middleGraph P C μ g n d r k v cal y x := by
  unfold middleGraph
  congr 1
  apply propext
  simp only [boxAnnulus,mem_setOf_eq,Pi.sub_apply]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · exact ⟨h₂ ▸ h₁,h₂.symm,by simpa only [abs_sub_comm] using h₃⟩
  · exact ⟨h₂ ▸ h₁,h₂.symm,by simpa only [abs_sub_comm] using h₃⟩

theorem measurable_middleGraph (n d r : ℝ) (k : I→ℕ) (x y : Prefix k (fun i=>Fin (m i))) :
    Measurable (fun z : State I×Flat V=>middleGraph P C μ g n d r k z.1 z.2 x y) := by
  let U : (State I×Flat V)→ℝ := (fun c=>stoppedPrefixWeight μ g k c x) ∘ Prod.snd
  let V₀ : (State I×Flat V)→ℝ := (fun c=>stoppedPrefixWeight μ g k c y) ∘ Prod.snd
  let F : (State I×Flat V)→J→ℝ := fun z=>translatedPrefixCenter P C z.1 n 0 x-
    translatedPrefixCenter P C z.1 n 0 y
  have hU : Measurable U := (measurable_stoppedPrefixWeight μ g k x).comp measurable_snd
  have hV : Measurable V₀ := (measurable_stoppedPrefixWeight μ g k y).comp measurable_snd
  have hF : Measurable F := ((measurable_translatedPrefixCenter P C n k x).comp measurable_fst).sub
    ((measurable_translatedPrefixCenter P C n k y).comp measurable_fst)
  have hA : MeasurableSet {z | 0<U z ∧ U z=V₀ z ∧ F z∈boxAnnulus d r} :=
    (measurableSet_lt measurable_const hU).inter ((measurableSet_eq_fun hU hV).inter
      ((compact_boxAnnulus d r).measurableSet.preimage hF))
  change Measurable (fun z=>decide (z∈{z | 0<U z ∧ U z=V₀ z ∧ F z∈boxAnnulus d r}))
  let T := {z | 0<U z ∧ U z=V₀ z ∧ F z∈boxAnnulus d r}
  have hBool : (fun z=>decide (z∈T))=(fun z=>if z∈T then true else false) := by
    funext z
    by_cases h : z∈T <;> simp [h]
  rw [show (fun z=>decide (z∈{z | 0<U z ∧ U z=V₀ z ∧ F z∈boxAnnulus d r}))=_ from hBool]
  exact Measurable.ite hA measurable_const measurable_const

def matchedPermutation (n d r : ℝ) (k : I→ℕ) (v : State I) (cal : Flat V) :
    Equiv.Perm (Prefix k (fun i=>Fin (m i))) :=
  (graphExchange_involution (middleGraph P C μ g n d r k v cal)).toPerm _

omit [Fintype J] in
theorem matchedPermutation_weight (n d r : ℝ) (k : I→ℕ) (v : State I) (cal : Flat V)
    (x : Prefix k (fun i=>Fin (m i))) :
    stoppedPrefixWeight μ g k cal (matchedPermutation P C μ g n d r k v cal x)=stoppedPrefixWeight μ g k cal x :=
  graphExchange_preserves_actual_weight _ _ (fun _ _ h=>(of_decide_eq_true h).2.1) x

def originalCoverAt (n d r : ℝ) (k : I→ℕ) (z : State I×Flat V) : ℝ :=
  ∑ x,if matchedPermutation P C μ g n d r k z.1 z.2 x≠x then stoppedPrefixWeight μ g k z.2 x else 0


theorem measurable_originalCoverAt (n d r : ℝ) (k : I→ℕ) :
    Measurable (originalCoverAt P C μ g n d r k) := by
  unfold originalCoverAt
  apply Finset.measurable_sum
  intro x _
  let G (z : State I×Flat V) := middleGraph P C μ g n d r k z.1 z.2
  have hx : Measurable (fun z=>graphExchange (G z) x) :=
    measurable_graphExchange_apply G (measurable_middleGraph P C μ g n d r k) x
  have hNe : MeasurableSet {z : State I×Flat V | graphExchange (G z) x ≠ x} :=
    (measurableSet_eq_fun hx (measurable_const (a:=x))).compl
  exact Measurable.ite hNe ((measurable_stoppedPrefixWeight μ g k x).comp measurable_snd) measurable_const

variable (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

def originalCover (n d r : ℝ) (z : State I×Flat V) : ℝ :=
  originalCoverAt P C μ g n d r (calCut e hδ hE n (fun i=>(z.1 i).1) z.2) z

set_option maxHeartbeats 800000 in
theorem measurable_originalCover (n d r : ℝ) : Measurable (originalCover P C μ g e hδ hE n d r) := by
  have hK : Measurable (fun z : State I×Flat V=>calCut e hδ hE n (fun i=>(z.1 i).1) z.2) :=
    measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) n
  let F : (I→ℕ) × (State I×Flat V) → ℝ := fun q=>originalCoverAt P C μ g n d r q.1 q.2
  have hF : Measurable F := measurable_from_prod_countable_right (fun k=>measurable_originalCoverAt P C μ g n d r k)
  change Measurable (fun z : State I×Flat V=>F (calCut e hδ hE n (fun i=>(z.1 i).1) z.2,z))
  exact hF.comp (hK.prodMk measurable_id)

end MultiplicativeConvolutions.OriginalMiddleMatching
