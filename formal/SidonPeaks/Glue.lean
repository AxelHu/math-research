import SidonPeaks.Encoding

/-! The all-layer Sidon argument of Section 3. The trimming and translations
must earn the stated spacing and residue hypotheses; this theorem combines
them into actual unique unordered sums across arbitrarily many layers. -/

namespace SidonPeaks.Glue

/-- Unordered sums of any two members, including repetitions, are unique. -/
def IsSidon (A : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

/-- The spacing and congruence properties of the retained, translated
layers imply the Sidon property of their full infinite union. -/
theorem sidon_union (A : ℕ → Set ℤ) (B M : ℕ → ℤ)
    (pos : ∀ j a, a ∈ A j → 0 < a)
    (upper : ∀ j a, a ∈ A j → a < 2*B j)
    (separate : ∀ k j, k < j → ∀ a ∈ A j, 4*B k < a)
    (hB : Monotone B)
    (spacing : ∀ j, ∀ a ∈ A j, ∀ a' ∈ A j, a ≠ a' → 4*B (j-3) < |a-a'|)
    (posM : ∀ j, 0 < M j)
    (near : ∀ k j, k ≤ j → j < k+3 → ∀ a ∈ A j, ∀ a' ∈ A j,
      ∃ n : ℤ, 16*|a-a'-n*M k|≤M k)
    (mid : ∀ k b, b ∈ A k → ∃ n : ℤ, 3*M k≤8*(b-n*M k) ∧ 8*(b-n*M k)≤5*M k)
    (small : ∀ k l, l<k → ∀ b' ∈ A l, 8*b'≤M k)
    (within : ∀ j, IsSidon (A j))
    (cross : ∀ j k, k<j → ∀ a ∈ A j, ∀ a' ∈ A j, ∀ b ∈ A k, ∀ b' ∈ A k,
      a-a'=b-b' → a=a') :
    IsSidon (⋃ j, A j) := by
  have order (j k l m : ℕ) (jk : k≤j) (lm : m≤l)
      {a b c d : ℤ} (ha : a ∈ A j) (hb : b ∈ A k) (hc : c ∈ A l) (hd : d ∈ A m)
      (e : a+b=c+d) : j=l := by
    rcases lt_trichotomy j l with h|h|h
    · have c' := separate j l h c hc
      have b' := (upper k b hb).trans_le (mul_le_mul_of_nonneg_left (hB jk) (by norm_num))
      linarith [upper j a ha,pos m d hd]
    · exact h
    · have a' := separate l j h a ha
      have d' := (upper m d hd).trans_le (mul_le_mul_of_nonneg_left (hB lm) (by norm_num))
      linarith [upper l c hc,pos k b hb]
  have finish (j k l : ℕ) (hk : k≤j) (hl : l≤j)
      {a b c d : ℤ} (ha : a ∈ A j) (hb : b ∈ A k) (hc : c ∈ A j) (hd : d ∈ A l)
      (e : a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    have order_small (j k l : ℕ) (hk : k≤j) (hl : l≤k)
        {a a' b b' : ℤ} (ha : a ∈ A j) (ha' : a' ∈ A j)
        (hb : b ∈ A k) (hb' : b' ∈ A l) (e : a-a'=b-b') : l=k := by
      apply residual_indices a a' b b' j k l hl hk e
      · intro hlk
        linarith [separate l k hlk b hb, upper l b' hb',pos l b' hb']
      · intro hf ne
        have hsp := spacing j a ha a' ha' ne
        have hbB := (upper k b hb).trans_le
          (mul_le_mul_of_nonneg_left (hB (show k≤j-3 by omega)) (by norm_num))
        linarith [pos l b' hb', pos k b hb]
      · intro hj hn hlt
        exact ⟨M k,posM k,near k j hj hn a ha a' ha',mid k b hb,
          (pos l b' hb').le,small k l hlt b' hb'⟩
    have kl : k=l := by
      rcases le_total k l with h|h
      · exact order_small j l k hl h ha hc hd hb (by omega)
      · exact (order_small j k l hk h hc ha hb hd (by omega)).symm
    subst l
    rcases lt_or_eq_of_le hk with h|h
    · have eq := cross j k h a ha c hc d hd b hb (by omega)
      exact Or.inl ⟨eq,by omega⟩
    · subst k
      exact within j a ha b hb c hc d hd e
  intro a ha b hb c hc d hd e
  obtain ⟨j,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨k,hb⟩ := Set.mem_iUnion.mp hb
  obtain ⟨l,hc⟩ := Set.mem_iUnion.mp hc
  obtain ⟨m,hd⟩ := Set.mem_iUnion.mp hd
  rcases le_total k j with h|h <;> rcases le_total m l with h'|h'
  · have eq := order j k l m h h' ha hb hc hd e
    subst l
    exact finish j k m h h' ha hb hc hd e
  · have eq := order j k m l h h' ha hb hd hc (by omega)
    subst m
    exact (finish j k l h h' ha hb hd hc (by omega)).symm
  · have eq := order k j l m h h' hb ha hc hd (by omega)
    subst l
    rcases finish k j m h h' hb ha hc hd (by omega) with hh|hh
    · exact Or.inr ⟨hh.2,hh.1⟩
    · exact Or.inl ⟨hh.2,hh.1⟩
  · have eq := order k j m l h h' hb ha hd hc (by omega)
    subst m
    rcases finish k j l h h' hb ha hd hc (by omega) with hh|hh
    · exact Or.inl ⟨hh.2,hh.1⟩
    · exact Or.inr ⟨hh.2,hh.1⟩

end SidonPeaks.Glue
