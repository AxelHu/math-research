import ConditionalPowers.OriginalGlobalSchubert
import Mathlib.Tactic
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ConditionalPowers.OriginalCountablePlanes
variable {Z:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
def Bad (k:ℕ) (B:Set (Submodule ℝ Z×ℕ)):Set (Z→L[ℝ]Z):=
  ⋃ w∈B,OriginalGlobalSchubert.variety k w.1 w.2
def Except (k:ℕ) (D r:ℝ≥0∞) (p:Submodule ℝ Z→Prop):Prop:=
  ∃ (B:Set (Submodule ℝ Z×ℕ)) (R:Set (Z→L[ℝ]Z)),B.Countable ∧ dimH (Bad k B)≤D ∧ MeasurableSet R ∧ dimH R≤r ∧
    ∀ K:Submodule ℝ Z,Module.finrank ℝ K=k → K.starProjection∉Bad k B∪R → p K
/-- Actual incidence varieties can be indexed differently for each
approximating system, without a common class-label type. -/
theorem pack {ι J:Type*} [Countable J] [Countable ι] {k:ℕ} (W:J→ι→Submodule ℝ Z) (L:J→Set (ι×ℕ))
    (R:Set (Z→L[ℝ]Z)) (p:Submodule ℝ Z→Prop) (D r:ℝ≥0∞)
    (bd:dimH (⋃ (j:J) (l:L j),OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2)≤D)
    (mr:MeasurableSet R) (rd:dimH R≤r)
    (good:∀ K:Submodule ℝ Z,Module.finrank ℝ K=k → K.starProjection∉(⋃ (j:J) (l:L j),OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2)∪R → p K):
    Except k D r p:=by
  classical
  let v:(Σ j:J,L j)→(Submodule ℝ Z×ℕ):=fun a=>(W a.1 a.2.val.1,a.2.val.2)
  have eq:Bad k (range v)=⋃ (j:J) (l:L j),OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2:=by
    ext x;simp only [Bad,mem_iUnion,mem_range]
    constructor
    · rintro ⟨_,⟨⟨j,l⟩,rfl⟩,h⟩;exact ⟨j,l,h⟩
    · rintro ⟨j,l,h⟩;exact ⟨_,⟨⟨j,l⟩,rfl⟩,h⟩
  exact ⟨range v,R,countable_range _,eq.symm ▸ bd,mr,rd,eq.symm ▸ good⟩
theorem all {k:ℕ} {D r:ℝ≥0∞} (p:ℕ→Submodule ℝ Z→Prop) (a:∀ n,Except k D r (p n)):
    Except k D r (fun K=>∀ n,p n K):=by
  classical
  choose B R count bd mr rd good using a
  let U:=⋃ n,B n
  let V:=⋃ n,R n
  have eq:Bad k U=⋃ n,Bad k (B n):=by
    ext x;simp only [Bad,U,mem_iUnion]
    constructor
    · rintro ⟨w,⟨n,hn⟩,hw⟩;exact ⟨n,w,hn,hw⟩
    · rintro ⟨n,w,hn,hw⟩;exact ⟨w,⟨n,hn⟩,hw⟩
  refine ⟨U,V,countable_iUnion count,?_,MeasurableSet.iUnion mr,?_,?_⟩
  · rw [eq,dimH_iUnion];exact iSup_le bd
  · dsimp [V];rw [dimH_iUnion];exact iSup_le rd
  · intro K rk out n;apply good n K rk;intro hx
    apply out;rcases hx with l|r
    · left;rw [eq];exact mem_iUnion.mpr ⟨n,l⟩
    · right;exact mem_iUnion.mpr ⟨n,r⟩
theorem tail {k:ℕ} {t:ℝ} (ht:(k:ℝ)<t) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t)):
    ∃ N:ℕ,∀ n:ℕ,(k:ℝ)<d (n+N) ∧ ⌈t⌉₊≤⌈d (n+N)⌉₊:=by
  have tp:0<t:=lt_of_le_of_lt (Nat.cast_nonneg k) ht
  have hc:0<⌈t⌉₊:=Nat.ceil_pos.mpr tp
  let a:=⌈t⌉₊-1
  have step:a+1=⌈t⌉₊:=by dsimp [a];omega
  have at':(a:ℝ)<t:=Nat.lt_ceil.mp (by omega)
  obtain ⟨N,hn⟩:=eventually_atTop.mp ((lim.eventually (lt_mem_nhds ht)).and (lim.eventually (lt_mem_nhds at')))
  refine ⟨N,fun n=>?_⟩
  have h:=hn (n+N) (by omega)
  exact ⟨h.1,step ▸ Nat.succ_le_of_lt (Nat.lt_ceil.mpr h.2)⟩
#print axioms pack
#print axioms all
#print axioms tail
end ConditionalPowers.OriginalCountablePlanes
