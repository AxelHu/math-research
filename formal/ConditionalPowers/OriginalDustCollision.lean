import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
open Set Filter Topology
namespace ConditionalPowers.OriginalDustCollision
/-- Signed differences of two ordinary binary base-four addresses, with the leading digit forced to be one. -/
inductive Diff : ℕ→ℤ→Prop
  | init:Diff 0 1
  | next {n:ℕ} {p:ℤ} (h:Diff n p) (a:ℤ) (lo:-1≤a) (hi:a≤1):Diff (n+1) (4*p+a)
theorem lower {n p} (h:Diff n p):(3:ℤ)^n≤p:=by
  induction h with
  | init=>simp
  | @next n p h a lo hi ih=>
    have pos:0<(3:ℤ)^n:=by positivity
    rw [pow_succ];omega
/-- First-generation difference intervals cover the entire invariant interval. Seven of the nine signed digit pairs already suffice for every 1≤t≤2. -/
theorem digit {t x:ℝ} (ht:1≤t) (hl:t≤2) (hx:|x|≤(1+t)/3):
    ∃ a b:ℤ,(-1≤a∧a≤1) ∧ (-1≤b∧b≤1) ∧ |4*x+(a:ℝ)-t*(b:ℝ)|≤(1+t)/3:=by
  obtain ⟨hlo,hhi⟩:=abs_le.mp hx
  by_cases h1:4*x≤-(1+t)+(1+t)/3
  · refine ⟨1,-1,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_one,Int.cast_neg,mul_neg,mul_one];apply abs_le.mpr;constructor <;> linarith
  by_cases h2:4*x≤-t+(1+t)/3
  · refine ⟨0,-1,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_one,Int.cast_zero,Int.cast_neg,mul_neg,mul_one];apply abs_le.mpr;constructor <;> linarith
  by_cases h3:4*x≤-1+(1+t)/3
  · refine ⟨1,0,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_one,Int.cast_zero,mul_zero];apply abs_le.mpr;constructor <;> linarith
  by_cases h4:4*x≤(1+t)/3
  · refine ⟨0,0,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_zero,mul_zero];apply abs_le.mpr;constructor <;> linarith
  by_cases h5:4*x≤1+(1+t)/3
  · refine ⟨-1,0,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_one,Int.cast_neg,Int.cast_zero,mul_zero];apply abs_le.mpr;constructor <;> linarith
  by_cases h6:4*x≤t+(1+t)/3
  · refine ⟨0,1,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_zero,Int.cast_one,mul_one];apply abs_le.mpr;constructor <;> linarith
  · refine ⟨-1,1,by norm_num,by norm_num,?_⟩;norm_num only [Int.cast_one,Int.cast_neg,mul_one];apply abs_le.mpr;constructor <;> linarith
theorem address {t:ℝ} (ht:1≤t) (hl:t≤2) (n:ℕ):
    ∃ p q:ℤ,Diff n p ∧ Diff n q ∧ |(p:ℝ)-t*(q:ℝ)|≤(1+t)/3:=by
  induction n with
  | zero=>refine ⟨1,1,.init,.init,?_⟩;norm_num only [Int.cast_one,mul_one];apply abs_le.mpr;constructor <;>linarith
  | succ n ih=>
    obtain ⟨p,q,hp,hq,hr⟩:=ih
    obtain ⟨a,b,ha,hb,near⟩:=digit ht hl hr
    refine ⟨4*p+a,4*q+b,hp.next a ha.1 ha.2,hq.next b hb.1 hb.2,?_⟩
    push_cast;convert near using 2;ring
/-- Rational exact collisions are dense throughout the full interval of slopes; the denominator is at least 3ⁿ at generation n. -/
theorem dense {t:ℝ} (ht:1≤t) (hl:t≤2) {ε:ℝ} (pos:0<ε):∃ n:ℕ,∃ p q:ℤ,Diff n p ∧ Diff n q ∧ 0<q ∧ |(p:ℝ)/q-t|<ε:=by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<3)
  obtain ⟨p,q,hp,hq,near⟩:=address ht hl n
  have bound:(3:ℝ)^n≤q:=by exact_mod_cast lower hq
  have positive:0<(q:ℝ):=lt_of_lt_of_le (by positivity : 0<(3:ℝ)^n) bound
  refine ⟨n,p,q,hp,hq,by exact_mod_cast positive,?_⟩
  rw [div_sub' positive.ne',abs_div,abs_of_pos positive,div_lt_iff₀ positive]
  have big:1<ε*(q:ℝ):=by have h:1/ε<q:=hn.trans_le bound;exact (div_lt_iff₀ pos).mp h |> fun h=>by linarith
  have b:(1+t)/3≤1:=by linarith
  simpa only [mul_comm] using (near.trans b).trans_lt big
#print axioms dense
end ConditionalPowers.OriginalDustCollision
