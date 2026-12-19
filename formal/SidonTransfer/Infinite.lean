import SidonTransfer.Allocation
import SidonTransfer.Density
import Mathlib.Order.Zorn
noncomputable section
open Set Finset Filter Topology
namespace SidonTransfer.Transfer
/-- The same Sidon assertion with set-valued binders rather than subtypes. -/
def Good (X : Set ℤ) : Prop := ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X,
  a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)
lemma good_iff (X : Set ℤ) : Good X ↔ Sidon (fun a : X => a.1) := by
  constructor
  · intro H a b c d h
    rcases H a a.property b b.property c c.property d d.property h with e|e
    · exact Or.inl ⟨Subtype.ext e.1,Subtype.ext e.2⟩
    · exact Or.inr ⟨Subtype.ext e.1,Subtype.ext e.2⟩
  · intro H a ha b hb c hc d hd h
    rcases H ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ h with e|e
    · exact Or.inl ⟨congrArg Subtype.val e.1,congrArg Subtype.val e.2⟩
    · exact Or.inr ⟨congrArg Subtype.val e.1,congrArg Subtype.val e.2⟩

lemma good_insert {A : Set ℤ} (hA : Good A) {t : ℤ} (ht : 0 < t)
    (hm : ∀ a∈A, 0 ≤ a ∧ 2*a < t) : Good (insert t A) := by
  intro a ha b hb c hc d hd h
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;> rcases hc with rfl|hc <;>
    rcases hd with rfl|hd
  all_goals first | exact hA _ ha _ hb _ hc _ hd h |
    (try have qa := hm _ ha); (try have qb := hm _ hb); (try have qc := hm _ hc);
    (try have qd := hm _ hd); omega

lemma infinite_continuation {B S : Set ℤ} (hB : Sidon (fun b : B => b.1)) (sub : B ⊆ S)
    (positive : ∀ i ∈ S, 0 < i) (unbd : ∀ n : ℕ, ∃ b ∈ S, (n : ℤ) < b) :
    ∃ T : Set ℤ, B ⊆ T ∧ T ⊆ S ∧ Sidon (fun b : T => b.1) ∧
      ∀ n : ℕ, ∃ b ∈ T, (n : ℤ) < b := by
  classical
  let A := {T : Set ℤ | T ⊆ S ∧ Good T}
  have chain (c : Set (Set ℤ)) (hc : c ⊆ A) (hd : IsChain (· ⊆ ·) c) (_ : c.Nonempty) :
      ∃ ub ∈ A, ∀ a∈c, a ⊆ ub := by
    use ⋃₀ c
    refine ⟨⟨Set.sUnion_subset (fun Y hY => (hc hY).1),?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    intro a ha b hb d hd' e he heq
    obtain ⟨s,ms,has⟩:= mem_sUnion.mp ha
    obtain ⟨t,mt,hbt⟩:= mem_sUnion.mp hb
    obtain ⟨u,mu,hdu⟩:= mem_sUnion.mp hd'
    obtain ⟨v,mv,hev⟩:= mem_sUnion.mp he
    obtain ⟨g,mg,sg,tg⟩ := hd.directedOn s ms t mt
    obtain ⟨k,mk,uk,vk⟩ := hd.directedOn u mu v mv
    obtain ⟨y,my,gy,ky⟩ := hd.directedOn g mg k mk
    exact (hc my).2 _ (gy (sg has)) _ (gy (tg hbt)) _ (ky (uk hdu)) _ (ky (vk hev)) heq
  obtain ⟨T,bt,mt⟩ := zorn_subset_nonempty A chain B ⟨sub,(good_iff B).2 hB⟩
  refine ⟨T,bt,mt.prop.1,(good_iff T).1 mt.prop.2,?_⟩
  intro n
  by_contra he
  push Not at he
  obtain ⟨t,ht,hlarge⟩ := unbd (2*n+1)
  have pos : 0 < t := positive _ ht
  have ht' : t∉T := fun h => by have := he t h; omega
  have good := good_insert mt.prop.2 pos (fun a ma =>
    ⟨(positive a (mt.prop.1 ma)).le,by have hh := he a ma; omega⟩)
  have fin : insert t T ⊆ T := mt.le_of_ge
    (show insert t T ∈ A from ⟨Set.insert_subset ht mt.prop.1,good⟩) (Set.subset_insert _ _)
  exact ht' (fin (Set.mem_insert _ _))

lemma count_tends {B : Set ℤ} (positive : ∀ i ∈ B, 0 < i)
    (unbd : ∀ n : ℕ, ∃ b ∈ B, (n : ℤ) < b) :
    Tendsto (fun n => (Density.initial B n).card) atTop atTop := by
  have mono : Monotone (fun n => (Density.initial B n).card) :=
    fun _ _ h => card_le_card (Density.initial_mono _ h)
  have reach (k : ℕ) : ∃ n, k ≤ (Density.initial B n).card := by
    induction k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨b,hb,hh⟩ := unbd n
      have eb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg (positive _ hb).le
      have hi : Density.initial B n ⊂ Density.initial B b.toNat := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Density.initial_mono _ (by omega),?_⟩
        intro h
        have hb' : b∈Density.initial B b.toNat := Density.mem_prefix.mpr ⟨positive _ hb,by omega,hb⟩
        rw [←h] at hb'
        exact (not_lt_of_ge (Density.mem_prefix.mp hb').2.1) hh
      exact ⟨b.toNat,Nat.succ_le_of_lt (hn.trans_lt (Finset.card_lt_card hi))⟩
  exact tendsto_atTop.2 (fun k => by
    obtain ⟨n,hn⟩ := reach k; exact Filter.eventually_atTop.2 ⟨n,fun j hj => hn.trans (mono hj)⟩)

end SidonTransfer.Transfer
