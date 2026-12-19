import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
open scoped BigOperators
namespace ConditionalPowers.OriginalDyadicNet
variable {A X:Type*} [Fintype A]
def depth (S:List A→Set X) (q:ℝ) (U:Set X) (w:List A):ℕ→ℝ
  | 0=>by classical exact if S w⊆U then 1 else 0
  | n+1=>min 1 (q*∑ a:A,depth S q U (a::w) n)
def cost (S:List A→Set X) (q:ℝ) (U:Set X) (w:List A):ℝ:=⨆ n:ℕ,depth S q U w n
theorem bounds (S:List A→Set X) {q:ℝ} (qp:0≤q) (U:Set X) (w:List A) (n:ℕ):0≤depth S q U w n ∧ depth S q U w n≤1:=by
  induction n generalizing w with
  | zero=>classical simp only [depth];split <;> norm_num
  | succ n ih=>exact ⟨le_min zero_le_one (mul_nonneg qp (Finset.sum_nonneg fun a _=>(ih (a::w)).1)),min_le_left ..⟩
theorem full (S:List A→Set X) (nest:∀ a w,S (a::w)⊆S w) {q:ℝ} (branch:1≤q*Fintype.card A)
    {U:Set X} (w:List A) (sub:S w⊆U) (n:ℕ):depth S q U w n=1:=by
  induction n generalizing w with
  | zero=>simp [depth,sub]
  | succ n ih=>simp only [depth,ih _ ((nest _ _).trans sub),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,min_eq_left branch]
theorem monotone (S:List A→Set X) (nest:∀ a w,S (a::w)⊆S w) {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A)
    (U:Set X) (w:List A):Monotone (depth S q U w):=by
  apply monotone_nat_of_le_succ;intro n
  induction n generalizing w with
  | zero=>
    by_cases sub:S w⊆U
    · rw [full S nest branch w sub 0,full S nest branch w sub 1]
    · simpa only [depth,if_neg sub] using (bounds S qp U w 1).1
  | succ n ih=>exact min_le_min_left _ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _=>ih _) qp)
theorem setmono (S:List A→Set X) {q:ℝ} (qp:0≤q) {U V:Set X} (inc:U⊆V) (w:List A) (n:ℕ):depth S q U w n≤depth S q V w n:=by
  induction n generalizing w with
  | zero=>classical by_cases h:S w⊆U
          · simp [depth,h,h.trans inc]
          · simp only [depth,if_neg h];split <;> norm_num
  | succ n ih=>exact min_le_min_left _ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _=>ih _) qp)
theorem depth_le (S:List A→Set X) {q:ℝ} (qp:0≤q) (U:Set X) (w:List A) (n:ℕ):depth S q U w n≤cost S q U w:=
  le_ciSup ⟨1,by rintro _ ⟨j,rfl⟩;exact (bounds S qp U w j).2⟩ n
theorem cost_bounds (S:List A→Set X) {q:ℝ} (qp:0≤q) (U:Set X) (w:List A):0≤cost S q U w ∧ cost S q U w≤1:=
  ⟨(bounds S qp U w 0).1.trans (depth_le _ qp _ _ 0),ciSup_le (fun n=>(bounds S qp U w n).2)⟩
theorem tendsto (S:List A→Set X) (nest:∀ a w,S (a::w)⊆S w) {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A)
    (U:Set X) (w:List A):Tendsto (depth S q U w) atTop (𝓝 (cost S q U w)):=
  tendsto_atTop_ciSup (monotone S nest qp branch U w) ⟨1,by rintro _ ⟨j,rfl⟩;exact (bounds S qp U w j).2⟩
theorem recurrence (S:List A→Set X) (nest:∀ a w,S (a::w)⊆S w) {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A)
    (U:Set X) (w:List A):cost S q U w=min 1 (q*∑ a:A,cost S q U (a::w)):=by
  have a:=(tendsto S nest qp branch U w).comp (tendsto_add_atTop_nat 1)
  have h:Tendsto (fun n:ℕ=>∑ i:A,depth S q U (i::w) n) atTop (𝓝 (∑ i:A,cost S q U (i::w))):=tendsto_finset_sum _ (fun i _=>tendsto _ nest qp branch _ _)
  exact tendsto_nhds_unique a (tendsto_const_nhds.min (h.const_mul q))
theorem costMono (S:List A→Set X) {q:ℝ} (qp:0≤q) {U V:Set X} (inc:U⊆V) (w:List A):cost S q U w≤cost S q V w:=
  ciSup_le fun n=>(setmono S qp inc w n).trans (depth_le _ qp _ _ n)
#print axioms recurrence
end ConditionalPowers.OriginalDyadicNet
