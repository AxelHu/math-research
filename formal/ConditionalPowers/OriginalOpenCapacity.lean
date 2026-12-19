import ConditionalPowers.OriginalFrostmanCapacity
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalOpenCapacity
variable {Y:Type*} [MetricSpace Y]
abbrev OpenOver (S:Set Y):={U:Set Y // IsOpen U ∧ S⊆U}
instance (S:Set Y):Nonempty (OpenOver S):=⟨⟨univ,isOpen_univ,subset_univ _⟩⟩
def outer (c:Set Y→ℝ) (S:Set Y):ℝ:=⨅ U:OpenOver S,c U.val
theorem le_open (c:Set Y→ℝ) (pos:∀ U,0≤c U) {S U:Set Y} (o:IsOpen U) (sub:S⊆U):outer c S≤c U:=
  ciInf_le (show BddBelow (range (fun U:OpenOver S=>c U.val)) from ⟨0,by rintro _ ⟨i,rfl⟩;exact pos _⟩) ⟨U,o,sub⟩
theorem mono (c:Set Y→ℝ) (pos:∀ U,0≤c U):Monotone (outer c):=by
  intro S T st;apply le_ciInf;intro U;exact le_open c pos U.property.1 (st.trans U.property.2)
theorem approx (c:Set Y→ℝ) (S:Set Y) {ε:ℝ} (h:0<ε):∃ U:OpenOver S,c U.val<outer c S+ε:=
  exists_lt_of_ciInf_lt (show outer c S<outer c S+ε by linarith)
def accum (U:ℕ→Set Y):ℕ→Set Y
  | 0=>U 0
  | n+1=>accum U n∪U (n+1)
omit [MetricSpace Y] in
theorem acc_self (U:ℕ→Set Y) (n:ℕ):U n⊆accum U n:=by cases n with | zero=>rfl | succ n=>exact subset_union_right
theorem acc_open {U:ℕ→Set Y} (o:∀ n,IsOpen (U n)) (n:ℕ):IsOpen (accum U n):=by induction n with | zero=>exact o 0 | succ n ih=>exact ih.union (o _)
omit [MetricSpace Y] in
theorem acc_mono (U:ℕ→Set Y):Monotone (accum U):=monotone_nat_of_le_succ (fun _=>subset_union_left)
/-- Strong subadditivity on open sets is enough for continuity from below of the open envelope even on arbitrary increasing sets. -/
theorem below (c:Set Y→ℝ) (pos:∀ U,0≤c U)
    (ssa:∀ U V,IsOpen U → IsOpen V → c (U∪V)+c (U∩V)≤c U+c V)
    (continuity:∀ U:ℕ→Set Y,(∀ n,IsOpen (U n)) → Monotone U → ∀ b:ℝ,(∀ n,c (U n)≤b) → c (⋃ n,U n)≤b)
    {S:ℕ→Set Y} (up:Monotone S) {t:ℝ} (bd:∀ n,outer c (S n)≤t):outer c (⋃ n,S n)≤t:=by
  by_contra! lt
  let ε:ℝ:=(outer c (⋃ n,S n)-t)/2
  have ep:0<ε:=by dsimp [ε];linarith
  let e:=fun n:ℕ=>ε*(1/2:ℝ)^(n+1)
  have pe (n):0<e n:=by dsimp [e];positivity
  choose V hv using fun n=>approx c (S n) (pe n)
  let U:=fun n=>(V n).val
  have uopen (n):IsOpen (U n):=(V n).property.1
  have sub (n):S n⊆U n:=(V n).property.2
  have each (n):c (accum U n)≤outer c (S n)+ε-e n:=by
    induction n with
    | zero=>
      change c (V 0).val≤_;have h:=hv 0;dsimp [e] at *;linarith
    | succ n ih=>
      have ov:S n⊆accum U n∩U (n+1):=fun x hx=>⟨acc_self _ _ (sub n hx),sub _ (up n.le_succ hx)⟩
      have q:=le_open c pos ((acc_open uopen n).inter (uopen (n+1))) ov
      have add:=ssa (accum U n) (U (n+1)) (acc_open uopen n) (uopen (n+1))
      have gain:c (U (n+1))<outer c (S (n+1))+e (n+1):=hv _
      have eq:e n=2*e (n+1):=by dsimp [e];rw [pow_succ (1/2:ℝ) (n+1)];ring
      change c (accum U n∪U (n+1))≤_;linarith
  have cover:(⋃ n,S n)⊆⋃ n,accum U n:=iUnion_mono fun n=>(sub n).trans (acc_self _ _)
  have oo:=le_open c pos (isOpen_iUnion (acc_open uopen)) cover
  have rr:=continuity _ (acc_open uopen) (acc_mono U) (t+ε) (fun n=>by linarith [each n,bd n,pe n])
  dsimp [ε] at *;linarith
theorem compact_side {K:ℕ→Set Y} (anti:Antitone K) (cp:∀ n,IsCompact (K n)) {U:Set Y} (o:IsOpen U) (sub:(⋂ n,K n)⊆U):∃ n,K n⊆U:=by
  by_contra! no
  let L:=fun n=>K n∩Uᶜ
  have live (n):(L n).Nonempty:=by obtain ⟨x,hx,nh⟩:=Set.not_subset.mp (no n);exact ⟨x,hx,nh⟩
  obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed L
    (fun n _ z=>⟨anti n.le_succ z.1,z.2⟩) live ((cp 0).inter_right o.isClosed_compl) (fun n=>(cp n).isClosed.inter o.isClosed_compl)
  have a:=mem_iInter.mp hx
  exact (a 0).2 (sub (mem_iInter.mpr fun n=>(a n).1))
#print axioms below
#print axioms compact_side
end ConditionalPowers.OriginalOpenCapacity
