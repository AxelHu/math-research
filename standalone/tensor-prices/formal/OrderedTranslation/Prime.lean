module

public import OrderedTranslation.Approximation
public import OrderedPhases.Cover
public import OrderedPhases.Relabel
public import OrderedPhases.Bridge

@[expose] public section

/-!
# Lifting for arbitrary additive prime-alphabet columns

One representative per distinct proper kernel suffices. This handles
zero columns and allows repeated or proportional columns, an arbitrary
nonempty index type, and any finite additive group as input.
-/

namespace OrderedPhases.Translation

variable {X J : Type*} [AddGroup X] {p : ℕ} [Fact p.Prime]

theorem hits_one {f : Dual X p} (hf : f ≠ 0) : ∃ x, f x = 1 := by
  have h : ∃ y, f y ≠ 0 := by
    by_contra! he
    exact hf (AddMonoidHom.ext he)
  obtain ⟨y,hy⟩ := h
  exact ⟨((f y)⁻¹).val • y, by
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,inv_mul_cancel₀ hy]⟩

def zeroSet (f : Dual X p) := {x | f x = 0}

theorem factor_kernel {f g : Dual X p} (hg : g ≠ 0) (h : zeroSet g ⊆ zeroSet f) :
    ∃ a : ZMod p, ∀ x, f x = g x * a := by
  obtain ⟨y,hy⟩ := hits_one hg
  refine ⟨f y,fun x => ?_⟩
  have hh : x - (g x).val • y ∈ zeroSet g := by
    change g _ = 0
    rw [map_sub,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,hy,mul_one,sub_self]
  have he : f (x - (g x).val • y) = 0 := h hh
  rwa [map_sub,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,sub_eq_zero] at he

theorem distinct_kernels {f g : Dual X p} (hf : f ≠ 0) (hg : g ≠ 0)
    (hne : zeroSet f ≠ zeroSet g) (s : ZMod p) :
    ∃ x, f x = s ∧ g x = 0 := by
  have hn : ¬ zeroSet g ⊆ zeroSet f := by
    intro h
    obtain ⟨a,ha⟩ := factor_kernel hg h
    have hne' : a ≠ 0 := by
      rintro rfl
      exact hf (AddMonoidHom.ext (fun t => by simp [ha]))
    exact hne (Set.Subset.antisymm (fun x hx => by
      change f x = 0 at hx
      rw [ha] at hx
      exact (mul_eq_zero.mp hx).resolve_right hne') h)
  obtain ⟨z,hz,ht⟩ := Set.not_subset.mp hn
  change g z = 0 at hz
  change f z ≠ 0 at ht
  refine ⟨(s / f z).val • z,?_,?_⟩
  · rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]
  rw [map_nsmul,hz,smul_zero]

theorem kernel_cover [Fintype J] (R : J → Dual X p)
    (hn : ∀ j, R j ≠ 0) (hd : Function.Injective (zeroSet ∘ R)) :
    Cover (inputs R) 0 (Fintype.card J - 3) := by
  apply singleton_cover
  · intro j s
    obtain ⟨x,hx⟩ := hits_one (hn j)
    refine ⟨s.val • x,?_,by simp⟩
    change R j _ = s
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,hx,mul_one]
  intro j k hjk s
  obtain ⟨x,hx,hz⟩ := distinct_kernels (hn j) (hn k) (fun he => hjk (hd he)) s
  exact ⟨x,hx,fun t ht => (Set.mem_singleton_iff.mp ht).symm ▸ hz⟩

variable [Fintype X] [DecidableEq X] [Nonempty J]

theorem prime_lifts (R : J → Dual X p) : Lifts (inputs R) := by
  classical
  by_cases hn : ∃ j, R j ≠ 0
  · let K := {s : Set X // ∃ j, R j ≠ 0 ∧ s = zeroSet (R j)}
    let index (k : K) := Classical.choose k.property
    let T (k : K) := R (index k)
    have rep (k : K) : T k ≠ 0 ∧ k.val = zeroSet (T k) := Classical.choose_spec k.property
    let : Fintype K := Fintype.ofFinite K
    have : Nonempty K := by
      obtain ⟨j,hj⟩ := hn
      exact ⟨⟨_,j,hj,rfl⟩⟩
    have hd : Function.Injective (zeroSet ∘ T) := by
      intro j k h
      exact Subtype.ext ((rep j).2.trans (h.trans (rep k).2.symm))
    have cover := kernel_cover T (fun k => (rep k).1) hd
    have lift := lifts_of_layers T cover (through X p _)
    have fwd : Simulates (inputs T) (inputs R) := by
      intro j
      by_cases hj : R j = 0
      · exact ⟨Classical.arbitrary K,fun _ => 0,fun x => by simp [inputs,hj]⟩
      let k : K := ⟨_,j,hj,rfl⟩
      have eq : zeroSet (R j) = zeroSet (T k) := (rep k).2
      obtain ⟨a,ha⟩ := factor_kernel (f := R j) (rep k).1 eq.ge
      exact ⟨k,fun t => t*a,ha⟩
    exact fwd.lifts (fun k => ⟨index k,id,fun _ => rfl⟩) lift
  have hz' : ∀ j, R j = 0 := by simpa only [not_exists,not_not] using hn
  intro z hz
  obtain ⟨w,hw,_⟩ := reference_word (0 : X) z (total_zero hz)
  exact ⟨w,fun j => by simp [readWord,inputs,hz'],hw⟩

theorem prime_injects (R : J → Dual X p) : Injects R :=
  (injects_iff R).mpr (prime_lifts R)

theorem prime_relabel {D : Type*} [DecidableEq D] (R : J → Dual X p)
    (b : J → ZMod p → D) (hb : ∀ j, Function.Injective (b j)) :
    Lifts (fun j x => b j (R j x)) := by
  intro z hz
  have hm : z ∈ relations (inputs R) := by
    rw [mem_relations]
    intro j s
    refine Eq.trans ?_ ((mem_relations _ z).mp hz j (b j s))
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : R j x = s <;> simp [inputs, (hb j).eq_iff, he]
  obtain ⟨w,hw,hc⟩ := prime_lifts R z hm
  exact ⟨w,fun j => hw.read j (fun t => FreeGroup.of (b j t)),hc⟩

theorem affine_lifts (R : J → Dual X p) (b : J → ZMod p) :
    Lifts (fun j x => R j x + b j) :=
  prime_relabel R (fun j t => t + b j) (fun _ _ _ h => add_right_cancel h)

end OrderedPhases.Translation
