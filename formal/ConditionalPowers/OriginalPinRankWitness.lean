import ConditionalPowers.OriginalPinRowSelection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPinRankWitness
variable {A E:Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
/-- The rank of an actual row observation is exactly the dimension of
the span of its constituent linear functionals. -/
theorem span_rank {n:ℕ} (R:Fin n→Module.Dual ℝ E):
    Module.finrank ℝ (Submodule.span ℝ (range R))=Module.finrank ℝ (LinearMap.pi R).range:=by
  classical
  let L:=LinearMap.pi R
  let b:=(Pi.basisFun ℝ (Fin n)).dualBasis
  have id' (i:Fin n):L.dualMap (b i)=R i:=by
    ext x;change (Pi.basisFun ℝ (Fin n)).dualBasis i (L x)=_
    simp [L]
  have eq:L.dualMap.range=Submodule.span ℝ (range R):=by
    rw [←Submodule.map_top,←b.span_eq,Submodule.map_span,←Set.range_comp]
    congr 2;funext i;exact id' i
  rw [←eq];exact L.finrank_range_dualMap_eq_finrank_range
open OriginalPinRowSelection
omit [FiniteDimensional ℝ E] in
private theorem selected_image (U:Submodule ℝ E) (R:ℕ→A→E) (a:ℕ→A) (n:ℕ):
    selected U R a n=U⊔Submodule.span ℝ (range (fun i:Fin n=>R i (a i))):=by
  induction n with
  | zero=>simp [selected]
  | succ n ih=>
    have eq:range (fun i:Fin (n+1)=>R i (a i))=range (fun i:Fin n=>R i (a i))∪{R n (a n)}:=by
      ext x;constructor
      · rintro ⟨i,rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h|h
        · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
        · exact Or.inr (by change R i.val (a i.val)=R n (a n);rw [h])
      · rintro (⟨i,rfl⟩|he)
        · exact ⟨i.castSucc,rfl⟩
        · exact ⟨Fin.last n,(mem_singleton_iff.mp he).symm⟩
    rw [selected,ih,eq,Submodule.span_union,sup_assoc]
/-- A genuine tuple drawn from prescribed nonempty open patches attains
the original min(rank, number of rows) away from coincidences. This
witness step uses only affine spanning on each patch. -/
theorem exists_rank [Nonempty A] {n:ℕ} (R:Fin n→A→Module.Dual ℝ E) (D:Fin n→Set A)
    (W:Submodule ℝ (Module.Dual ℝ E)) (ne:∀ i,(D i).Nonempty)
    (span:∀ i,W≤Submodule.span ℝ {f | ∃ z∈D i,∃ w∈D i,f=R i z-R i w}):
    ∃ a∈univ.pi D,min (Module.finrank ℝ W) n≤Module.finrank ℝ (LinearMap.pi (fun i=>R i (a i))).range:=by
  classical
  let rr:=fun (i:ℕ) (a:A)=>if h:i<n then R ⟨i,h⟩ a else 0
  let dd:=fun i:ℕ=>if h:i<n then D ⟨i,h⟩ else univ
  obtain ⟨a,ha,rank⟩:=select (⊥:Submodule ℝ (Module.Dual ℝ E)) W rr dd n
    (fun i hi=>by simpa [dd,hi] using ne ⟨i,hi⟩) (fun i hi=>by simpa [dd,rr,hi] using span ⟨i,hi⟩)
  refine ⟨fun i=>a i,(fun i _=>by simpa [dd,i.isLt] using ha i i.isLt),?_⟩
  rw [selected_image,bot_sup_eq] at rank
  have rr' (i:Fin n):rr i (a i)=R i (a i):=by simp [rr,i.isLt]
  rw [←span_rank];rw [finrank_bot,Nat.zero_add] at rank
  have eq:(fun i:Fin n=>rr i.val (a i.val))=(fun i:Fin n=>R i (a i)):=funext rr'
  rw [eq] at rank;exact rank
#print axioms span_rank
#print axioms exists_rank
end ConditionalPowers.OriginalPinRankWitness
