import MultiplicativeConvolutions.RightAssociatedExchange
import MultiplicativeConvolutions.FiniteEntropyCapacity

/-! A stopped-word probability can be disclosed by polynomially many
count vectors, not by revealing the ordered stopped word. -/
noncomputable section
namespace MultiplicativeConvolutions.StoppedWeightDisclosure
open MeasureTheory Set
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

abbrev WeightLetter (V : I→Type*) (m : I→ℕ) := Σ i,V i × Fin (m i)
abbrev CountCode (V : I→Type*) (m k : I→ℕ) :=
  WeightLetter V m → Fin (Fintype.card (Σ i,Fin (k i))+1)

def letterAt {k : I→ℕ} (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) (a : Σ i,Fin (k i)) :
    WeightLetter V m := ⟨a.1,cal (a.1,a.2.val),w a⟩

def countCode {k : I→ℕ} (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) : CountCode V m k :=
  fun c=>⟨(Finset.univ.filter (fun a=>letterAt cal w a=c)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)⟩

def weightFromCode {k : I→ℕ} (u : CountCode V m k) : ℝ :=
  ∏ c : WeightLetter V m,(atomKernel (μ c.1) (g c.1) c.2.1 {c.2.2}).toReal ^ (u c).val

theorem weight_from_counts {k : I→ℕ} (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) :
    weightFromCode μ g (countCode cal w)=stoppedPrefixWeight μ g k cal w := by
  rw [stoppedPrefixWeight_product_atoms]
  let p (c : WeightLetter V m) := (atomKernel (μ c.1) (g c.1) c.2.1 {c.2.2}).toReal
  simpa only [weightFromCode,countCode,Finset.prod_const,
    letterAt,p] using (Finset.prod_fiberwise' Finset.univ (letterAt cal w) p)

omit [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] in
theorem countCode_entropy_bound (k : I→ℕ) (p : CountCode V m k→ℝ)
    (hp : ∀ u,0≤p u) (h1 : ∑ u,p u=1) :
    entropy p≤(Fintype.card (WeightLetter V m):ℝ)*Real.log ((∑ i,k i : ℕ)+1 : ℝ) := by
  have h := entropy_le_log_supported p hp h1 Finset.univ (fun u h=>False.elim (h (Finset.mem_univ u)))
  simpa only [Finset.card_univ,CountCode,Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Real.log_pow] using h

end MultiplicativeConvolutions.StoppedWeightDisclosure
