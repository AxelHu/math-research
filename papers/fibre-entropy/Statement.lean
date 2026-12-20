import FibreEntropy

/-! Main theorem signatures of Preprint 264. -/

open MeasureTheory TwoStrips FibreEntropy Real

example {P a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hP : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1)) :
    ∃ B : Sites, (B.card : ℝ) ≤ 100000000000*side a d^2 ∧
      (∀ p ∈ B, ((p.1+p.2+1 : ℕ) : ℝ) ≤ 40000000*side a d^2) ∧
      Separates P a d B :=
  separating_record ha hd hP hcrit

example {P a d N M : ℕ} {B : Sites} {x y : ℝ} (h : Separates P a d B)
    (hd : 0 < d) (hN : ∀ q ∈ B, q.1+q.2 ≤ N) (hM : (a*P+1)^N ≤ d*M)
    (ht : digit M ((d : ℝ)*x) = digit M ((d : ℝ)*y))
    (he : ∀ q ∈ B, carry P a x q = carry P a y q) :
    digit d x = digit d y ∧ digit (d*M) x = digit (d*M) y :=
  h.finite hd hN hM ht he

example {μ : Measure ℝ} [IsProbabilityMeasure μ] {P a d : ℕ}
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hU : d.Coprime P)
    (hcrit : a = 2 → d.Coprime (P+1))
    (hP : Invariant μ P) (hQ : Invariant μ (a*P+1)) :
    fibreEntropy μ d ≤ 1000000000000 * (1 + log d / scale a) *
      profile ((a : ℝ)^2 * ∫ x, sqDist x ∂μ) :=
  fibre_entropy ha hd hU hcrit hP hQ

example {μ : Measure ℝ} [IsProbabilityMeasure μ] {P a d M : ℕ}
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hU : d.Coprime P)
    (hcrit : a = 2 → d.Coprime (P+1))
    (hP : Invariant μ P) (hQ : Invariant μ (a*P+1))
    (hM : (a*P+1)^precision a d ≤ d*M) :
    max (fibreEntropy μ d) (gridEntropy μ (d*M) - tailEntropy μ d M) ≤
      entropyLimit a d μ :=
  fibre_entropy_finite ha hd hU hcrit hP hQ hM

#print axioms FibreEntropy.exists_plan
#print axioms FibreEntropy.Plan.record_card
#print axioms FibreEntropy.projected_residue
#print axioms FibreEntropy.universal_record
#print axioms FibreEntropy.separating_record
#print axioms FibreEntropy.Separates.exact
#print axioms FibreEntropy.Separates.finite
#print axioms FibreEntropy.decoding_entropy
#print axioms FibreEntropy.fibre_entropy
#print axioms FibreEntropy.fibre_entropy_finite
#print axioms FibreEntropy.choose_mask
