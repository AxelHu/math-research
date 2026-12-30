module

public import OrderedSquarefree.Multiplier

@[expose] public section

/-! # Coprime products preserve ordered lifting on every subfamily -/

noncomputable section
namespace OrderedPhases.Squarefree

lemma bezout {M : Type*} [AddCommGroup M] (S : AddSubgroup M) {z : M} {m n : ℕ}
    (hc : m.Coprime n) (hm : m • z ∈ S) (hn : n • z ∈ S) : z ∈ S := by
  have he : (m.gcdA n) • (m • z) + (m.gcdB n) • (n • z) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℤ m, ← Nat.cast_smul_eq_nsmul ℤ n, ← mul_smul,
      ← mul_smul, mul_comm (m.gcdA n), mul_comm (m.gcdB n), ← add_smul,
      ← Nat.gcd_eq_gcd_ab, hc, Nat.cast_one, one_smul]
  exact he ▸ S.add_mem (S.zsmul_mem hm (m.gcdA n)) (S.zsmul_mem hn (m.gcdB n))

variable {I A B : Type*} [Fintype A] [Fintype B] [Group A] [Group B]
    {D E : I → Type*} [∀ i, Group (D i)] [∀ i, Group (E i)]
    (L : ∀ i, A →* D i) (R : ∀ i, B →* E i)

def product := combined (fun i => L i) R

omit [Group A] [Group B] in
lemma swap_eval (z : A × B → ℤ) (f : B × A → ℤ) :
    eval f (fun x => z x.swap) = eval (fun x => f x.swap) z := by
  rw [eval_int, eval_int]
  exact Fintype.sum_equiv (Equiv.prodComm B A) _ _ (fun _ => rfl)

lemma swap_words {s : Finset I} {z : A × B → ℤ}
    (h : (fun x => z x.swap) ∈ words (product R L) s) : z ∈ words (product L R) s := by
  obtain ⟨w, hw, hc⟩ := h
  refine ⟨send Prod.swap w, ?_, ?_⟩
  · intro i hi
    rw [send_read]
    exact hw.read i hi (fun y => FreeGroup.of y.swap)
  intro f
  rw [send_signed, hc, swap_eval]
  rfl

theorem coprime_product (hl : CompleteTable (fun i => L i)) (hr : CompleteTable (fun i => R i))
    (hcop : (Fintype.card A).Coprime (Fintype.card B)) : CompleteTable (product L R) := by
  intro s z hz hb
  have ha : (multiplier L s).Coprime (multiplier R s) :=
    Nat.Coprime.of_dvd_left (multiplier_dvd L s)
      (Nat.Coprime.of_dvd_right (multiplier_dvd R s) ((hcop.pow_left _).pow_right _))
  apply bezout _ ha _ (multiply R hl s z hz hb)
  have ht : (∑ x : B × A, z x.swap) = 0 :=
    ((Equiv.prodComm B A).sum_comp z).trans hz
  have he : Balanced (product R L) s (fun x => z x.swap) := by
    intro i hi f
    rw [swap_eval]
    exact hb i hi (fun y => f y.swap)
  exact swap_words L R (multiply L hr _ _ ht he)

end OrderedPhases.Squarefree
