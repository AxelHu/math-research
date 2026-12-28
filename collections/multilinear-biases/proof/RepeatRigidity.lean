import Balance
import BiasRigidity

/-! Exact rigidity for an unbounded number of samples. The second
position is essential to identify the radical of a sum of copies. -/
noncomputable section
namespace LawComparison
open BiasSpectrum BiasRigidity Set
open scoped BigOperators Classical

variable {κ A : Type} [DecidableEq κ] [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)] {f : (∀ i, X i) → A}

def copies (f : (∀ i, X i) → A) (n : ℕ) (x : ∀ i, Fin n → X i) : A :=
  ∑ j, f (fun i => x i j)

lemma copies_linear (hf : ∀ i, LinearAt (input i) f) (n : ℕ) :
    ∀ i, LinearAt (input i) (copies f n) := by
  intro i x y z
  unfold copies
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [input,ite_apply,Pi.add_apply] using
    hf i (fun l => x l j) (fun l => y l j) (fun l => z l j)

lemma one_nonzero (hf : ∀ i, LinearAt (input i) f) (i : κ)
    (x : ∀ i, X i) (h : x i = 0) : f x = 0 := by
  have he : input i x 0 = x := by
    funext l
    by_cases e : i = l
    · subst l; simp [input,h]
    simp [input,e]
  have hz := hf i x 0 0
  simpa [he] using hz

lemma isolate (hf : ∀ i, LinearAt (input i) f) {n : ℕ} (j : Fin n)
    (x : ∀ i, X i) (i : κ) :
    copies f n (fun l => Pi.single j (x l)) = f x := by
  unfold copies
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    exact one_nonzero hf i _ (by simp [hr])
  · simp

variable [Fintype A] [∀ i, Fintype (X i)]

omit [∀ i, Fintype (X i)] in
lemma slot_apply (i : κ) {n : ℕ} (x : ∀ l, Fin n → X l)
    (v : Fin n → X i) (j : Fin n) :
    (fun l => atSlot i x v l j) = atSlot i (fun l => x l j) (v j) := by
  funext l
  by_cases hl : i = l
  · subst l; simp [atSlot,input]
  simp [atSlot,input,hl]

lemma kernel_copies [Nontrivial κ] (hf : ∀ i, LinearAt (input i) f)
    {n : ℕ} (i : κ) (v : Fin n → X i) :
    v ∈ kernel (copies_linear hf n) i ↔ ∀ j, v j ∈ kernel hf i := by
  simp only [mem_kernel,copies,slot_apply]
  constructor
  · intro h j x
    have he := h (fun l => Pi.single j (x l))
    rw [Finset.sum_eq_single j] at he
    · simpa using he
    · intro r _ hr
      obtain ⟨l,hl⟩ := exists_ne i
      exact one_nonzero hf l _ (by simp [atSlot,input,hr,Ne.symm hl])
    · simp
  · intro h x
    exact Finset.sum_eq_zero (fun j _ => h j _)

lemma index_copies [Nontrivial κ] (hf : ∀ i, LinearAt (input i) f) (n : ℕ) (i : κ) :
    (kernel (copies_linear hf n) i).index = (kernel hf i).index ^ n := by
  let e : kernel (copies_linear hf n) i ≃ (Fin n → kernel hf i) := {
    toFun := fun v j => ⟨v.val j,(kernel_copies hf i _).mp v.property j⟩
    invFun := fun u => ⟨fun j => (u j).val,(kernel_copies hf i _).mpr (fun j => (u j).property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=kernel (copies_linear hf n) i))
  rw [AddSubgroup.card_mul_index, Nat.card_congr e]
  have hc (V : Type) [Finite V] : Nat.card (Fin n → V) = Nat.card V ^ n := by
    letI := Fintype.ofFinite V
    simp [Nat.card_eq_fintype_card]
  rw [hc,hc,←mul_pow,AddSubgroup.card_mul_index]

variable [Fintype κ] [Nonempty κ] {a b : ℕ}

lemma copies_balanced (hf : ∀ i, LinearAt (input i) f) (a b : ℕ) :
    (𝔼 x, if copies f (a+b) x = 0 then (1:ℝ) else 0) = balance f a b := by
  let e : (∀ i, Fin (a+b) → X i) ≃ (Fin (a+b) → ∀ i, X i) :=
    ⟨fun x j i => x i j,fun y i j => y j i,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty κ)
  have h : ∀ χ, law f χ = (‖law f χ‖ : ℂ) := mean_eq_bias (input_switch i) (hf i)
  have hh : balance f (a+b) 0 = balance f a b := by
    rw [←mixed_law,←mixed_law,mixed_eq h,mixed_eq h,add_zero]
  rw [←hh]
  calc
    _ = 𝔼 u, if sampleSum f (a+b) u = 0 then (1:ℝ) else 0 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      simp [balance,sampleSum,PolynomialSpectrum.prod_real]
      rfl

theorem repeat_rigidity [Nontrivial κ] {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ B : ℕ, ∀ (Y : κ → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
      (G : Type) [AddCommGroup G] [Fintype G] (g : (∀ i, Y i) → G)
      (hg : ∀ i, LinearAt (input i) g) (a b : ℕ), 0 < a+b → balance g a b = r →
        Nat.card (AddSubgroup.closure (range g)) ≤ B ∧ 2^(a+b) ≤ B ∧
          ∀ i, (kernel hg i).index ^ (a+b) ≤ B := by
  obtain ⟨B,hB⟩ := vector_rigidity (κ:=κ) hr
  refine ⟨B,?_⟩
  intro Y _ _ G _ _ g hg a b hp he
  obtain ⟨hc,hk⟩ := hB _ _ _ (copies_linear hg (a+b)) ((copies_balanced hg a b).trans he)
  have hi (i : κ) : (kernel hg i).index ^ (a+b) ≤ B :=
    (index_copies hg (a+b) i) ▸ hk i
  let i : κ := Classical.arbitrary κ
  have hm : range g ⊆ range (copies g (a+b)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,isolate hg ⟨0,hp⟩ x i⟩
  refine ⟨le_trans (Nat.card_le_card_of_injective
      (Set.inclusion (AddSubgroup.closure_mono hm)) (Set.inclusion_injective _)) hc,?_,hi⟩
  have hl : 1 < (kernel hg i).index := by
    have hne : kernel hg i ≠ ⊤ := by
      intro ht
      have hv (x : ∀ j, Y j) : g x = 0 := by
        have hx : x i ∈ kernel hg i := by rw [ht]; trivial
        have heq : atSlot i x (x i) = x := by
          rw [atSlot_self]
          funext j
          simp [input]
        simpa only [heq] using (mem_kernel hg).mp hx x
      apply ne_of_lt hr'
      rw [←he]
      simp [balance, sampleSum, hv]
    have hpos : 0 < (kernel hg i).index := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_pos
    have hn := mt AddSubgroup.index_eq_one.mp hne
    omega
  exact (Nat.pow_le_pow_left hl (a+b)).trans (hi i)

end LawComparison
