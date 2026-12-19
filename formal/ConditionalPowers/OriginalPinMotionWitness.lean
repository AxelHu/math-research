import ConditionalPowers.OriginalPinRowSelection
import ConditionalPowers.OriginalProjectiveMotion
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPinMotionWitness
open OriginalPinRowSelection
variable {X V:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- For a prescribed pin index, complete its row and a genuine pin
derivative to an independent augmented system using actual values on
the other pin patches. There is no common preselected witness tuple. -/
theorem witness {n:ℕ} (i:Fin (n+1)) (D:Fin (n+1)→Set X) (op:∀ j,IsOpen (D j)) (ne:∀ j,(D j).Nonempty)
    (R:Fin (n+1)→X→V) (der:∀ x∈D i,DifferentiableAt ℝ (R i) x)
    (W:Submodule ℝ V) (big:n+2≤Module.finrank ℝ W)
    (span:∀ j,W≤Submodule.span ℝ {v|∃ x∈D j,∃ y∈D j,v=R j x-R j y})
    (broad:∀ B:Set X,IsOpen B → B.Nonempty → B⊆D i → ∀ v:V,∃ x∈B,R i x∉Submodule.span ℝ {v}):
    ∃ (a:Fin (n+1)→X),a∈univ.pi D ∧ ∃ u:X,n+2≤
      Module.finrank ℝ (Submodule.span ℝ (range (Fin.cons (fderiv ℝ (R i) (a i) u) (fun j=>R j (a j))))):=by
  classical
  obtain ⟨x,hx,nz,u,extra⟩:=OriginalProjectiveMotion.exists_transverse (D i) (op i) (ne i) (R i) der broad
  let v:=R i x
  let w:=fderiv ℝ (R i) x u
  let K:=Submodule.span ℝ ({v,w}:Set V)
  have kv:v∈K:=Submodule.subset_span (by simp)
  have kw:w∈K:=Submodule.subset_span (by simp)
  have one:Submodule.span ℝ {v}<K:=lt_of_le_of_ne (Submodule.span_le.mpr (by simpa using kv)) (fun he=>extra (he.symm ▸ kw))
  have two:2≤Module.finrank ℝ K:=by
    have lt:=Submodule.finrank_lt_finrank_of_lt one
    rw [finrank_span_singleton nz] at lt;omega
  let rr:=fun (j:ℕ) (z:X)=>if h:j<n then R (i.succAbove ⟨j,h⟩) z else 0
  let dd:=fun j:ℕ=>if h:j<n then D (i.succAbove ⟨j,h⟩) else univ
  obtain ⟨z,hz,rank⟩:=select K W rr dd n (fun j hj=>by simpa [dd,hj] using ne (i.succAbove ⟨j,hj⟩))
    (fun j hj=>by simpa [dd,rr,hj] using span (i.succAbove ⟨j,hj⟩))
  let a:Fin (n+1)→X:=i.insertNth x (fun j=>z j.val)
  have ai:a i=x:=Fin.insertNth_apply_same ..
  have aj (j:Fin n):a (i.succAbove j)=z j.val:=Fin.insertNth_apply_succAbove ..
  let rows : Fin (n+2)→V :=Fin.cons w (fun j=>R j (a j))
  let S:=Submodule.span ℝ (range rows)
  have hw:w∈S:=Submodule.subset_span ⟨0,rfl⟩
  have hrow (j:Fin (n+1)):R j (a j)∈S:=Submodule.subset_span ⟨j.succ,rfl⟩
  have lim (m:ℕ) (hm:m≤n):selected K rr z m≤S:=by
    induction m with
    | zero=>
      change K≤S
      apply Submodule.span_le.mpr
      have hv:=hrow i;rw [ai] at hv
      exact insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩
    | succ m ih=>
      change selected K rr z m⊔Submodule.span ℝ {rr m (z m)}≤S
      apply sup_le (ih (by omega)) (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
      let j:Fin n:=⟨m,by omega⟩
      have he:=hrow (i.succAbove j)
      rw [aj] at he
      have lt:m<n:=by omega
      simpa [rr,lt,j] using he
  refine ⟨a,?_,u,?_⟩
  · intro j _;rcases i.eq_self_or_eq_succAbove j with e|⟨l,e⟩
    · subst j;rwa [ai]
    · subst j;rw [aj];simpa [dd,l.isLt] using hz l.val l.isLt
  · rw [ai];change n+2≤Module.finrank ℝ S
    exact (le_min big (by omega)).trans (rank.trans (Submodule.finrank_mono (lim n le_rfl)))
#print axioms witness
end ConditionalPowers.OriginalPinMotionWitness
