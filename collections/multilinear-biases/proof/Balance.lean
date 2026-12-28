import LawComparison

/-! Realize each mixed statistic by two independent sums and pass to the set
of values on finite polynomial maps without an outer closure. -/
noncomputable section
namespace LawComparison
open BiasSpectrum PolynomialSpectrum Set
open scoped BigOperators Classical Ordinal

variable {X A : Type} [Fintype X] [AddCommGroup A] [Fintype A]

def sampleSum (P : X → A) (n : ℕ) (u : Fin n → X) := ∑ i, P (u i)

omit [Fintype A] in
lemma sample_fourier (P : X → A) (χ : AddChar A ℂ) (n : ℕ) :
    law (sampleSum P n) χ = law P χ ^ n := by
  induction n with
  | zero => simp [law,mean,sampleSum]
  | succ n ih =>
    let e := Fin.consEquiv (n:=n) (fun _ => X)
    calc
      _ = law (fun z : X × (Fin n → X) => P z.1 + sampleSum P n z.2) χ := by
        symm
        apply Fintype.expect_equiv e
        intro z
        unfold sampleSum
        rw [Fin.sum_univ_succ (n:=n)]
        rfl
      _ = _ := by rw [law_product, Pi.mul_apply, ih, pow_succ']

def balance (P : X → A) (a b : ℕ) : ℝ :=
  𝔼 z : (Fin a → X) × (Fin b → X),
    if sampleSum P a z.1 = sampleSum P b z.2 then 1 else 0

lemma mixed_law (P : X → A) (a b : ℕ) : mixed a b (law P) = balance P a b := by
  have h (χ : AddChar A ℂ) :
      law (fun y => -sampleSum P b y) χ = starRingEnd ℂ (law P χ) ^ b := by
    rw [←map_pow, ←sample_fourier]
    simp only [law,mean,AddChar.map_neg_eq_conj,conj_expect]
  have hz := zero_fourier (fun z : (Fin a → X) × (Fin b → X) =>
    sampleSum P a z.1 + -sampleSum P b z.2)
  simp only [law_product (sampleSum P a) (fun y => -sampleSum P b y)] at hz
  simp only [Pi.mul_apply, sample_fourier,h,←sub_eq_add_neg,sub_eq_zero] at hz
  rw [mixed,hz,balance]
  simp [Fintype.expect_eq_sum_div_card, -Nat.cast_mul, -Fintype.card_prod]

def values (k a b : ℕ) (A : Type) [AddCommGroup A] : Set ℝ :=
  {t | ∃ (X : Alphabet) (P : X.obj → A), Poly k P ∧ balance P a b = t}

theorem values_eq (k a b : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    values k a b A = mixed a b '' exactLaws k A := by
  ext t
  constructor
  · rintro ⟨X,P,h,rfl⟩
    exact ⟨law P,⟨X,P,h,rfl⟩,mixed_law P a b⟩
  · rintro ⟨_,⟨X,P,h,rfl⟩,rfl⟩
    exact ⟨X,P,h,(mixed_law P a b).symm⟩

theorem values_compact (k a b : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    IsCompact (values k a b A) := by
  rw [values_eq,←attained]
  exact (cloud_compact _ _).image (mixed_cont _ _)

theorem values_last (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A]
    {a b : ℕ} (hp : 0 < a+b) :
    stage (values (d+2) a b A) (ω^(d:Rank)*(primeLength (Nat.card A):Rank)) =
      {(Fintype.card A:ℝ)⁻¹} := by
  rw [values_eq,mixed_last d A hp]

end LawComparison
