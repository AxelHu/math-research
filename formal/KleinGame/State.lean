import KleinGame.Signs

/-!
# A normalized state with thirty-two equal-modulus coefficients
-/

noncomputable section
namespace KleinGame

def support : Finset Basis := Finset.univ.filter fun u => marked u = true

theorem mem_support (u : Basis) : u ∈ support ↔ marked u = true := by
  simp [support]

private def encode (v : Fin 2 × Q × Q) : Basis := code v.1 v.2.1 v.2.2

private theorem injective : Function.Injective encode := by
  intro p q hp
  obtain ⟨k,a,b⟩ := p
  obtain ⟨l,c,d⟩ := q
  have h₀ : a = c := congrFun hp 0
  have h₁ : b = d := congrFun hp 1
  subst c d
  have uniq : ∀ (i j : Fin 2) (t : Q),
      2 * Fin.ofNat 4 i.val - t = 2 * Fin.ofNat 4 j.val - t → i = j := by decide
  have h := uniq k l a (congrFun hp 2)
  rw [h]

theorem count : support.card = 32 := by
  have h : support = Finset.univ.image encode := by
    ext u
    rw [mem_support, Finset.mem_image]
    constructor
    · intro hm
      obtain ⟨k,hk⟩ := decode u hm
      exact ⟨(k,u 0,u 1), Finset.mem_univ _, hk⟩
    rintro ⟨⟨k,a,b⟩,_,rfl⟩
    exact code_marked k a b
  rw [h, Finset.card_image_of_injective _ injective, Finset.card_univ]
  simp [Q]

def state (u : Basis) : ℂ :=
  if marked u then phase (square u) / (Real.sqrt 32 : ℂ) else 0

private theorem probability (u : Basis) (h : marked u = true) :
    star (state u) * state u = (1:ℂ)/32 := by
  have hs : (↑(Real.sqrt 32) : ℂ) * ↑(Real.sqrt 32) = 32 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [state, if_pos h, star_div₀, div_mul_div_comm, phase_unit,
    Complex.star_def, Complex.conj_ofReal, hs]

theorem normalized : (∑ u, star (state u) * state u) = 1 := by
  calc
    _ = ∑ _u ∈ support, (1:ℂ)/32 := by
      rw [support, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      split
      · exact probability _ ‹_›
      rename_i hn
      simp [state, hn]
    _ = 1 := by
      rw [Finset.sum_const, count, nsmul_eq_mul]
      norm_num

end KleinGame
