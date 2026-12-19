import ConditionalPowers.OriginalFrostmanFront
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
namespace ConditionalPowers.OriginalSymbolicCylinders
open OriginalFrostmanFront
def cyl {A:Type*}:List A→Set (ℕ→A)
  | []=>univ
  | a::w=>cyl w∩{x|x w.length=a}
def pref {A:Type*} (x:ℕ→A):ℕ→List A
  | 0=>[]
  | n+1=>x n::pref x n
@[simp] theorem pref_length {A:Type*} (x:ℕ→A) (n:ℕ):(pref x n).length=n:=by induction n with | zero=>rfl | succ n ih=>simp [pref,ih]
theorem member {A:Type*} (x:ℕ→A) (w:List A):x∈cyl w ↔ pref x w.length=w:=by
  induction w with
  | nil=>simp [cyl,pref]
  | cons a w ih=>change (x∈cyl w ∧ _ ↔ _);simp [pref,ih,and_comm]
theorem coords {A:Type*} (x y:ℕ→A) (n:ℕ):pref x n=pref y n ↔ ∀ j<n,x j=y j:=by
  induction n with
  | zero=>simp [pref]
  | succ n ih=>simp only [pref,List.cons.injEq,ih];constructor
               · rintro ⟨a,b⟩ j lt;rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with eq|less
                 · simpa [eq] using a
                 · exact b _ less
               · intro a;exact ⟨a _ n.lt_succ_self,fun j h=>a j (Nat.lt_succ_of_lt h)⟩
theorem equals {A:Type*} (x:ℕ→A) (n:ℕ):cyl (pref x n)=PiNat.cylinder x n:=by
  ext y;rw [member,pref_length,coords,PiNat.mem_cylinder_iff]
theorem nest {A:Type*} (a:A) (w:List A):cyl (a::w)⊆cyl w:=inter_subset_left
theorem exists_mem {A:Type*} [Nonempty A] (w:List A):(cyl w).Nonempty:=by
  classical
  induction w with
  | nil=>exact ⟨fun _=>Classical.choice inferInstance,trivial⟩
  | cons a w ih=>
    obtain ⟨x,hx⟩:=ih;let y:=update x w.length a
    have e:pref y w.length=pref x w.length:=(coords _ _ _).mpr fun j lt=>update_of_ne (ne_of_lt lt) _ _
    exact ⟨y,(member y w).mpr (e.trans ((member x w).mp hx)),update_self _ _ _⟩
theorem parent {A:Type*} (k:ℕ) (j:Words A k) (w:List A):cyl (label k j w)⊆cyl w:=by
  induction k generalizing w with
  | zero=>rfl
  | succ n ih=>exact (ih j.2 (j.1::w)).trans (nest ..)
theorem len {A:Type*} (k:ℕ) (j:Words A k) (w:List A):(label k j w).length=w.length+k:=by
  induction k generalizing w with | zero=>rfl | succ n ih=>change (label n j.2 (j.1::w)).length=_;rw [ih];simp;omega
variable {A:Type*} [TopologicalSpace A] [DiscreteTopology A]
theorem clopen (w:List A):IsClopen (cyl w):=by
  induction w with
  | nil=>exact isClopen_univ
  | cons a w ih=>exact ih.inter ((show IsClopen ({a}:Set A) from ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage (continuous_apply w.length))
theorem basic {x:ℕ→A} {U:Set (ℕ→A)} (hx:x∈U) (o:IsOpen U):∃ k,cyl (pref x k)⊆U:=by
  obtain ⟨_,⟨y,k,rfl⟩,mem,sub⟩:=(PiNat.isTopologicalBasis_cylinders (fun _:ℕ=>A)).exists_subset_of_mem_open hx o
  exact ⟨k,by rw [equals,PiNat.mem_cylinder_iff_eq.mp mem];exact sub⟩
variable [Fintype A] [Nonempty A]
/-- A compact prefix covered by two open sets has a uniform finite resolution at which each subprefix belongs to at least one of them. -/
theorem uniform {U V:Set (ℕ→A)} (u:IsOpen U) (v:IsOpen V) (w:List A) (cover:cyl w⊆U∪V):
    ∃ k:ℕ,∀ j:Words A k,cyl (label k j w)⊆U ∨ cyl (label k j w)⊆V:=by
  classical
  have get (x:cyl w):∃ n:ℕ,cyl (pref x.val n)⊆U ∨ cyl (pref x.val n)⊆V:=by
    rcases cover x.property with h|h
    · obtain ⟨n,s⟩:=basic h u;exact ⟨n,Or.inl s⟩
    · obtain ⟨n,s⟩:=basic h v;exact ⟨n,Or.inr s⟩
  choose n h using get
  let D:=fun x:cyl w=>cyl (pref x.val (n x))
  obtain ⟨L,cov⟩:=(clopen w).isClosed.isCompact.elim_finite_subcover D (fun x=>(clopen _).isOpen) (by
    intro x hx;exact mem_iUnion.mpr ⟨⟨x,hx⟩,(member _ _).mpr (by simp)⟩)
  let k:=∑ x∈L,n x
  refine ⟨k,fun j=>?_⟩
  let W:=label k j w;obtain ⟨x,hx⟩:=exists_mem W
  obtain ⟨z,inL,hit⟩:=mem_iUnion₂.mp (cov (parent k j w hx))
  have le:n z≤W.length:=by rw [len];exact (Finset.single_le_sum (f:=n) (fun _ _=>Nat.zero_le _) inL).trans (Nat.le_add_left _ _)
  have included:cyl W⊆D z:=by
    intro y hy;apply (member _ _).mpr;rw [pref_length];apply (coords _ _ _).mpr;intro i li
    have eq:=((member _ _).mp hy).trans ((member _ _).mp hx).symm
    have pair:pref x (n z)=pref z.val (n z):=by simpa [D,member] using hit
    exact ((coords _ _ _).mp eq i (li.trans_le le)).trans ((coords _ _ _).mp pair i li)
  exact (h z).imp (fun t=>included.trans t) (fun t=>included.trans t)
#print axioms uniform
end ConditionalPowers.OriginalSymbolicCylinders
