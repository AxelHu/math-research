import SidonTransfer
open Set Filter Real
noncomputable section
namespace SidonTransfer.IndependentSpectrum

open Classical in
def cardAt (X : Set ℤ) (x : ℝ) : ℕ :=
    ((Finset.Icc 1 (⌊x⌋₊:ℤ)).filter (fun a => a∈X)).card

def sidon (X : Set ℤ) : Prop :=
    ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X, a+b=c+d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def lowerOrder (X : Set ℤ) : ℝ :=
    liminf (fun x : ℝ => log (cardAt X x) / log x) atTop

def exponents (T : Set ℤ) : Set ℝ :=
    { a | ∃ X ⊆ T, X.Infinite ∧ sidon X ∧ lowerOrder X=a }

lemma unbounded_iff_infinite {A : Set ℤ} (hA : ∀ a∈A, 0 < a) :
    Exponents.unbounded A ↔ A.Infinite := by
  constructor
  · intro h fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    obtain ⟨b,hb,hh⟩ := h m.toNat
    have := hm hb
    omega
  · intro h n
    by_contra! hf
    exact h ((Set.finite_Icc (1:ℤ) n).subset (fun s hs => ⟨hA s hs,hf s hs⟩))

lemma exponents_eq {T : Set ℤ} (hT : ∀ t∈T, 0<t) :
    exponents T = Exponents.attained T := by
  ext a
  refine ⟨?_,?_⟩
  · rintro ⟨X,hs,hX,hd,he⟩
    have hp : ∀ x∈X, 0<x := fun x hx => hT x (hs hx)
    exact ⟨X,hs,hp,(unbounded_iff_infinite hp).2 hX,hd,he⟩
  · rintro ⟨X,hs,hp,hu,hd,he⟩
    exact ⟨X,hs,(unbounded_iff_infinite hp).1 hu,hd,he⟩

/-- Main assertion of Corollary 1.2, with actual positive integer sets,
real thresholds and an actual liminf. The dense-target hypothesis
is (x^{1-o(1)}): the complementary upper bound is automatic. -/
theorem paper_1_2 (T : Set ℤ) (hT : ∀ t∈T, 0<t)
    (hDense : ∀ e : ℝ, e<1 → ∀ᶠ x : ℝ in atTop, x^e≤(cardAt T x:ℝ)) :
    exponents T = exponents { n | 0<n } := by
  rw [exponents_eq hT,exponents_eq (T := {n : ℤ | 0<n}) (fun _ h => h)]
  exact Exponents.attained_eq hT (Exponents.unbounded_of_nearFull hDense) hDense

theorem primes_same_exponents :
    exponents { p | 0<p ∧ p.toNat.Prime } = exponents { n | 0<n } := by
  exact paper_1_2 _ (fun _ h => h.1) Exponents.prime_nearFull

theorem erdos_39_endpoint_equivalence :
    (1/2:ℝ) ∈ exponents { p | 0<p ∧ p.toNat.Prime } ↔
    (1/2:ℝ) ∈ exponents { n | 0<n } := by
  rw [primes_same_exponents]

theorem erdos_39_endpoint_upper {X : Set ℤ} (hpos : ∀ x∈X, 0<x)
    (hi : X.Infinite) (hs : sidon X) : lowerOrder X≤1/2 :=
  Exponents.half_upper hpos ((unbounded_iff_infinite hpos).2 hi) hs

/-- Corollary 1.3: the input peaks all belong to one Sidon set. The
logarithmic step and lower peak size hypotheses are given with their
eventual epsilon quantifiers, rather than an unspecified big-O constant. -/
theorem paper_1_3 (A T : Set ℤ) (hA : sidon A) (hT : ∀ a∈T, 0<a)
    (hd : ∀ e : ℝ, e<1 → ∀ᶠ x : ℝ in atTop, x^e≤(cardAt T x:ℝ))
    (X : ℕ → ℝ) (hX : Tendsto X atTop atTop) (hmono : Monotone X)
    (b t : ℝ) (hb : 0<b) (hb1 : b≤1/2) (ht : 1≤t)
    (hstep : ∀ e>0, ∀ᶠ n in atTop, log (X (n+1)) ≤ (t+e)*log (X n))
    (hcount : ∀ e>0, ∀ᶠ n in atTop, (X n)^(b-e) ≤ (cardAt A (X n):ℝ)) :
    ∃ B ⊆ T, B.Infinite ∧ sidon B ∧ b/(b+(1-b)*t) ≤ lowerOrder B := by
  obtain ⟨B,hBT,hUB,hgood,horder⟩ := Exponents.peak_transfer hA hT hd hX hmono hb hb1 ht hstep hcount
  exact ⟨B,hBT,(unbounded_iff_infinite (fun a ha => hT a (hBT ha))).1 hUB,hgood,horder⟩

/-- In particular, square-root peaks with strictly sub-√2 log spacing
would yield one set with a lower exponent strictly above the benchmark.
This is an implication, not an assertion that such peaks exist. -/
theorem square_root_peaks_improve (A T : Set ℤ) (hA : sidon A) (hT : ∀ a∈T, 0<a)
    (hd : ∀ e : ℝ, e<1 → ∀ᶠ x : ℝ in atTop, x^e≤(cardAt T x:ℝ))
    (X : ℕ → ℝ) (hX : Tendsto X atTop atTop) (hmono : Monotone X)
    (t : ℝ) (ht : 1≤t) (hst : t<√2)
    (hstep : ∀ e>0, ∀ᶠ n in atTop, log (X (n+1)) ≤ (t+e)*log (X n))
    (hcount : ∀ e>0, ∀ᶠ n in atTop, (X n)^((1/2:ℝ)-e) ≤ (cardAt A (X n):ℝ)) :
    ∃ B ⊆ T, B.Infinite ∧ sidon B ∧ √2-1 < lowerOrder B := by
  obtain ⟨B,hBT,hu,hs,h⟩ := paper_1_3 A T hA hT hd X hX hmono (1/2) t
    (by norm_num) (by norm_num) ht hstep hcount
  refine ⟨B,hBT,hu,hs,lt_of_lt_of_le ?_ h⟩
  have H : 0 < (1/2:ℝ)+(1-1/2)*t := by linarith
  have hsq : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < √(2:ℝ) := by positivity
  have hg : 0 < √(2:ℝ)-1 := by nlinarith
  apply (lt_div_iff₀ H).2
  calc
    _ < (√(2:ℝ)-1)*(1/2+(1-1/2)*√(2:ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) hg
    _ = 1/2 := by nlinarith

#print axioms paper_1_2
#print axioms paper_1_3
#print axioms square_root_peaks_improve
#print axioms primes_same_exponents
#print axioms erdos_39_endpoint_equivalence
#print axioms erdos_39_endpoint_upper

end SidonTransfer.IndependentSpectrum
