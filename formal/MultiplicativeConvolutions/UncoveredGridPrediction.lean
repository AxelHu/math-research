import MultiplicativeConvolutions.OriginalMiddleMatching
import MultiplicativeConvolutions.StoppedWeightDisclosure
import MultiplicativeConvolutions.ExchangeShiftGeometry
import MultiplicativeConvolutions.MiddleJumpGeometry

/-! Use the first retained representative (choice over a finite set suffices)
of a parent-cell/weight fiber. Only the actual word need avoid the
boundary: the representative can depend on the shift. -/
noncomputable section
namespace MultiplicativeConvolutions.UncoveredGridPrediction
open MeasureTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.MeasurableMaximalExchange
open MultiplicativeConvolutions.ExchangeShiftGeometry
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

theorem close_of_uncovered (v : State I) (cal : Flat V) (k : I→ℕ) (n d r : ℝ)
    (x y : Prefix k (fun i=>Fin (m i)))
    (hx : matchedPermutation P C μ g n d r k v cal x=x)
    (hy : matchedPermutation P C μ g n d r k v cal y=y)
    (hp : 0<stoppedPrefixWeight μ g k cal x)
    (he : stoppedPrefixWeight μ g k cal x=stoppedPrefixWeight μ g k cal y)
    (hd : 0<d)
    (hNear : ∀ i,|translatedPrefixCenter P C v n 0 x i-translatedPrefixCenter P C v n 0 y i|≤r) :
    ∀ i,|translatedPrefixCenter P C v n 0 x i-translatedPrefixCenter P C v n 0 y i|<d := by
  intro i
  by_contra! hi
  have hxy : x≠y := by rintro rfl; simp [hd.not_ge] at hi
  have hG : middleGraph P C μ g n d r k v cal x y=true :=
    decide_eq_true ⟨hp,he,hNear,⟨i,hi⟩⟩
  rcases graphExchange_edge_cover (middleGraph P C μ g n d r k v cal)
    (middleGraph_symm P C μ g n d r k v cal) x y hxy hG with h|h
  · exact h hx
  · exact h hy

variable {A B : Type*} [Nonempty A]

def rep (tag : A→B) (ok : A→Prop) (b : B) : A :=
  if h : ∃ x,ok x ∧ tag x=b then h.choose else Classical.arbitrary A

theorem rep_spec (tag : A→B) (ok : A→Prop) (x : A) (hx : ok x) :
    ok (rep tag ok (tag x)) ∧ tag (rep tag ok (tag x))=tag x := by
  have h : ∃ y,ok y ∧ tag y=tag x := ⟨x,hx,rfl⟩
  simpa [rep,h] using h.choose_spec

theorem abs_sub_lt_one_of_same_parent (x y z : ℝ) (h : ⌊x+z⌋=⌊y+z⌋) : |x-y|<1 := by
  have h₁ := Int.floor_le (x+z)
  have h₂ := Int.lt_floor_add_one (x+z)
  have h₃ := Int.floor_le (y+z)
  have h₄ := Int.lt_floor_add_one (y+z)
  rw [h] at h₁ h₂
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem near_child_label (x y s ε : ℝ) (h : |x-y|<ε)
    (hSafe : ⌊x-ε+s⌋=⌊x+ε+s⌋) : ⌊x+s⌋=⌊y+s⌋ := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hε := (abs_nonneg (x-y)).trans_lt h
  have hx := Int.floor_mono (by linarith : x-ε+s≤x+s)
  have hx' := Int.floor_mono (by linarith : x+s≤x+ε+s)
  have hy := Int.floor_mono (by linarith : x-ε+s≤y+s)
  have hy' := Int.floor_mono (by linarith : y+s≤x+ε+s)
  omega

open MultiplicativeConvolutions.StoppedWeightDisclosure

theorem actual_parent_prediction (v : State I) (cal : Flat V) (k : I→ℕ) (n d a : ℝ)
    (hd : 0<d) (ha : 0<a) (parent child : J→ℝ) :
    let X := translatedPrefixCenter P C v n 0 (k:=k)
    let p := stoppedPrefixWeight μ g k cal
    let f := matchedPermutation P C μ g n (d/a) (1/a) k v cal
    let tag := fun w=>(countCode cal w,fun j=>⌊a*X w j+parent j⌋)
    let ok := fun w=>f w=w ∧ 0<p w
    ∀ x,ok x→
      let y := rep tag ok (tag x)
      (∀ j,⌊2*a*X x j-2*d+child j⌋=⌊2*a*X x j+2*d+child j⌋)→
      (fun j=>⌊2*a*X x j+child j⌋)=(fun j=>⌊2*a*X y j+child j⌋) := by
  intro X p f tag ok x hx y hSafe
  have h := rep_spec tag ok x hx
  have he : p x=p y := by
    have hC : countCode cal y=countCode cal x := congrArg Prod.fst h.2
    exact ((weight_from_counts μ g cal x).symm.trans (congrArg (weightFromCode μ g) hC.symm)).trans
      (weight_from_counts μ g cal y)
  have hClose : ∀ j,|X x j-X y j|<d/a :=
    close_of_uncovered P C μ g v cal k n (d/a) (1/a) x y hx.1 h.1.1 hx.2 he (div_pos hd ha)
      fun j=>by
        have heq : ⌊a*X x j+parent j⌋=⌊a*X y j+parent j⌋ := (congrFun (congrArg Prod.snd h.2) j).symm
        have hb := abs_sub_lt_one_of_same_parent _ _ _ heq
        rw [←mul_sub,abs_mul,abs_of_pos ha] at hb
        exact (le_div_iff₀ ha).mpr (by linarith)
  funext j
  apply near_child_label _ _ _ (2*d) _ (hSafe j)
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2*a)]
  have h₁ := (lt_div_iff₀ ha).mp (hClose j)
  linarith

end MultiplicativeConvolutions.UncoveredGridPrediction
