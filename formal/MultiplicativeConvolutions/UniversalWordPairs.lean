import MultiplicativeConvolutions.CalendarInformationBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Count all possible stopped words across all starting states and calendars,
not merely all words at a single fixed vector of stopping depths. -/
noncomputable section
namespace MultiplicativeConvolutions.UniversalWordPairs
open Filter
open scoped Classical BigOperators
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CalendarInformationBounds
variable {I : Type*} [Fintype I] (m : I→ℕ)

abbrev BWord (K : ℕ) := Σ k : I→Fin (K+1),Prefix (fun i=>(k i).val) (fun i=>Fin (m i))
abbrev Letters := ∀ i,Option (Fin (m i))
def enc (K : ℕ) (w : BWord m K) (j : Fin K) (i : I) : Option (Fin (m i)) :=
  if h : j.val<(w.1 i).val then some (w.2 ⟨i,⟨j.val,h⟩⟩) else none

omit [Fintype I] in
theorem enc_injective (K : ℕ) : Function.Injective (enc m K) := by
  rintro ⟨k,w⟩ ⟨k',w'⟩ hh
  have hle {u v : I→Fin (K+1)} {x : Prefix (fun i=>(u i).val) (fun i=>Fin (m i))}
      {y : Prefix (fun i=>(v i).val) (fun i=>Fin (m i))}
      (h : enc m K ⟨u,x⟩=enc m K ⟨v,y⟩) (i : I) : (v i).val≤(u i).val := by
    by_contra! hlt
    let j : Fin K := ⟨(u i).val,by have h' := (v i).isLt;omega⟩
    have hf := congrFun (congrFun h j) i
    simp only [enc,j,lt_irrefl,dif_neg,not_false_eq_true,hlt,dif_pos] at hf
    contradiction
  have hk : k=k' := funext (fun i=>Fin.ext (le_antisymm (hle hh.symm i) (hle hh i)))
  subst k'
  have hw : w=w' := by
    funext p
    obtain ⟨i,d⟩ := p
    let j : Fin K := ⟨d.val,by have h : d.val<(k i).val := d.isLt;have h':=(k i).isLt;omega⟩
    have H := congrFun (congrFun hh j) i
    simpa only [enc,j,dif_pos d.isLt,Option.some.injEq] using H
  subst w'
  rfl

theorem exponential_pair_budget (δ : ℝ) (hδ : 0<δ) :
    ∃ β : ℝ,0<β ∧ ∀ n : ℕ,1≤n →
      (Fintype.card (BWord m (cutCap δ n) × BWord m (cutCap δ n)):ℝ)≤Real.exp ((β-1)*n) := by
  classical
  let D := (Fintype.card (Letters m):ℝ)
  have hD : 1≤D := by dsimp only [D];exact_mod_cast (show 1≤Fintype.card (Letters m) from Fintype.card_pos)
  have hlog : 0≤Real.log D := Real.log_nonneg hD
  let β := 1+2*(1/δ+1)*Real.log D
  refine ⟨β,by dsimp [β];positivity,fun n hn=>?_⟩
  let K := cutCap δ n
  have hk : (K:ℝ)≤(1/δ+1)*n := by
    have hh := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hδ.le)).le
    change (⌈(n:ℝ)/δ⌉₊:ℝ)≤_
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    linarith only [hh,hn',show (1/δ+1)*(n:ℝ)=n/δ+n by ring]
  have hc : (Fintype.card (BWord m K):ℝ)≤D^K := by
    have H := Fintype.card_le_of_injective _ (enc_injective m K)
    simp only [Fintype.card_fun,Fintype.card_fin] at H
    dsimp only [D,Letters];exact_mod_cast H
  have he : D^K=Real.exp ((K:ℝ)*Real.log D) := by rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  rw [Fintype.card_prod,Nat.cast_mul]
  calc
    _ ≤ D^K*D^K := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (2*((K:ℝ)*Real.log D)) := by rw [he,←Real.exp_add];congr 1;ring
    _ ≤ Real.exp ((β-1)*n) := by
      apply Real.exp_le_exp.mpr;dsimp [β]
      nlinarith only [mul_le_mul_of_nonneg_right hk hlog]


/-- Fixed before choosing any cone, incidence law or scale. -/
def pairBeta (δ : ℝ) (hδ : 0<δ) := (exponential_pair_budget m δ hδ).choose

theorem pairBeta_pos (δ : ℝ) (hδ : 0<δ) : 0<pairBeta m δ hδ :=
  (exponential_pair_budget m δ hδ).choose_spec.1

theorem pairBeta_budget (δ : ℝ) (hδ : 0<δ) (n : ℕ) (hn : 1≤n) :
    (Fintype.card (BWord m (cutCap δ n)×BWord m (cutCap δ n)):ℝ)≤Real.exp ((pairBeta m δ hδ-1)*n) :=
  (exponential_pair_budget m δ hδ).choose_spec.2 n hn

end MultiplicativeConvolutions.UniversalWordPairs
