module

public import PriceRecordArity.Diagonal

/-! Recover both the common letter permutations and the phases for
the original state, with no auxiliary word labels. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {J A B C D : Type*} [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : A → J → C} {s : B → J → D} {f : A → UnitAddCircle} {g : B → UnitAddCircle}
  {M N : J → Gate C D}

def perm (e : J → C ≃ D) : (J → C) ≃ (J → D) := Equiv.piCongrRight e

theorem follows_tensor {e : J → C ≃ D} (h : ∀ j, Follows (M j) (e j)) :
    Follows (tensor M) (perm e) := by
  intro x z
  rw [tensor_ne]
  exact ⟨fun hi => funext fun j => ((h j) _ _).mp (hi j),
    fun he j => ((h j) _ _).mpr (congrFun he j)⟩

theorem plain_entry {U V : Gate A B} {u v : A ≃ B} (hu : Follows U u)
    (hv : Follows V v) (T : Matrix A A ℂ) (a b : A) :
    (U.M * T * V.Mᵀ) (u a) (v b) = U.M (u a) a * T a b * V.M (v b) b := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem b (mem_univ _)]
  · rw [Matrix.mul_apply,sum_eq_single_of_mem a (mem_univ _),Matrix.transpose_apply]
    intro z _ hz
    have hn : U.M (u a) z = 0 := not_ne_iff.mp fun h => hz (u.injective ((hu _ _).mp h))
    rw [hn,zero_mul]
  · intro z _ hz
    have hn : V.M (v b) z = 0 := not_ne_iff.mp fun h => hz (v.injective ((hv _ _).mp h))
    rw [Matrix.transpose_apply,hn,mul_zero]

theorem Plain.monomial (h : Plain r s f g M N) (hr : Function.Injective r)
    (hs : Erasure s) (ho : ∀ j c, ∃ x, r x j = c) :
    ∃ v : J → C ≃ D, ∀ j, Follows (N j) (v j) := by
  have he (j : J) (a : C) (b d : D) (hb : (N j).M b a ≠ 0) (hd : (N j).M d a ≠ 0) : b = d := by
    obtain ⟨x,rfl⟩ := ho j a
    exact h.frozen hr hs x j b d hb hd
  choose v hv using fun j => common_permutation (N j) (N j) (he j)
  exact ⟨v,fun j => (hv j).1⟩

theorem Plain.common (h : Plain r s f g M N) (hr : Function.Injective r)
    (hs : Erasure s) (ho : ∀ j c, ∃ x, r x j = c) :
    ∃ e : J → C ≃ D, Paired M N e := by
  obtain ⟨d,hd⟩ := h.swap.monomial hr hs ho
  obtain ⟨e,he⟩ := h.monomial hr hs ho
  have hm := follows_tensor hd
  have hn := follows_tensor he
  have eq : d = e := by
    funext j
    apply Equiv.ext
    intro c
    obtain ⟨x,rfl⟩ := ho j c
    suffices perm d (r x) = perm e (r x) from congrFun this j
    by_contra hne
    have hz : diagonal s g (perm d (r x)) (perm e (r x)) = 0 :=
      sum_eq_zero fun y _ => ite_eq_right fun he' => hne (he'.1.symm.trans he'.2)
    unfold Plain at h
    rw [← h,plain_entry hm hn,diagonal_at hr,ite_eq_left rfl] at hz
    exact mul_ne_zero (mul_ne_zero ((hm _ _).mpr rfl) (wave_ne_zero _)) ((hn _ _).mpr rfl) hz
  subst d
  exact ⟨e,fun j => ⟨hd j,he j⟩⟩

/-- On the forced support the two phase entries per letter multiply. -/
theorem paired_diagonal {e : J → C ≃ D} (p : J → C) :
    (tensor M).M (perm e p) p * (tensor N).M (perm e p) p =
      ∏ j, (M j).M (e j (p j)) (p j) * (N j).M (e j (p j)) (p j) := by
  rw [prod_mul_distrib]
  rfl

end PhasePrices.RecordArity
