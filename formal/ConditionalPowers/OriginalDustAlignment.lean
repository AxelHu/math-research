import ConditionalPowers.OriginalDustCollision
import ConditionalPowers.OriginalDustWords
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalDustAlignment
open OriginalDustCollision OriginalDustWords
theorem bits {n:ℕ} {p:ℤ} (h:Diff n p):∃ u v:Fin (n+1)→Bit,p=data _ u-data _ v:=by
  induction h with
  | init=>exact ⟨fun _=>1,fun _=>0,by norm_num [data]⟩
  | @next n p h a lo hi ih=>
    obtain ⟨u,v,eq⟩:=ih
    have choose:∃ b c:Bit,a=(b.val:ℤ)-c.val:=by
      interval_cases a
      · exact ⟨0,1,by norm_num⟩
      · exact ⟨0,0,by norm_num⟩
      · exact ⟨1,0,by norm_num⟩
    obtain ⟨b,c,d⟩:=choose
    refine ⟨Fin.cons b u,Fin.cons c v,?_⟩
    rw [eq,d];simp only [data,Fin.cons_zero,Fin.cons_succ];ring
def score (t:ℝ) {n:ℕ} (w:Word n):ℝ:=(X w:ℝ)+t*(Y w:ℝ)
theorem collide {n:ℕ} {p q:ℤ} (hp:Diff n p) (hq:Diff n q):
    ¬Injective (score ((p:ℝ)/q) (n:=n+1)):=by
  obtain ⟨a,b,ea⟩:=bits hp
  obtain ⟨c,d,ec⟩:=bits hq
  let u:Word (n+1):=fun j=>(a j,d j)
  let v:Word (n+1):=fun j=>(b j,c j)
  have pos:0<q:=lt_of_lt_of_le (by positivity : (0:ℤ)<3^n) (lower hq)
  have nq:(q:ℝ)≠0:=by exact_mod_cast pos.ne'
  have eq:score ((p:ℝ)/q) u=score ((p:ℝ)/q) v:=by
    change (data _ a:ℝ)+(p:ℝ)/q*(data _ d:ℝ)=(data _ b:ℝ)+(p:ℝ)/q*(data _ c:ℝ)
    have pp:(p:ℝ)=(data _ a:ℝ)-(data _ b:ℝ):=by exact_mod_cast ea
    have qq:(q:ℝ)=(data _ c:ℝ)-(data _ d:ℝ):=by exact_mod_cast ec
    field_simp;rw [pp,qq];ring
  intro f
  have same:d=c:=congrArg (fun w:Word (n+1)=>fun j=>(w j).2) (f eq)
  rw [same,sub_self] at ec
  exact pos.ne' ec
theorem dense_bad {t:ℝ} (ht:1≤t) (hl:t≤2) {ε:ℝ} (pos:0<ε):
    ∃ s:ℝ,|s-t|<ε ∧ ∃ n:ℕ,0<n ∧ ¬Injective (score s (n:=n)):=by
  obtain ⟨n,p,q,hp,hq,_,close⟩:=OriginalDustCollision.dense ht hl pos
  exact ⟨_,close,n+1,by omega,collide hp hq⟩
#print axioms dense_bad
end ConditionalPowers.OriginalDustAlignment
