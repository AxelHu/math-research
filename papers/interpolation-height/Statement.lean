import InterpolationHeight

/-!
# Height growth in sequential interpolation

Selected statements with all their analytic and arithmetic hypotheses.
The common circuit constructions and the large finite certificates are
specified separately in the paper.
-/

open InterpolationHeight Filter Topology Finset

example {I : Type*} [Fintype I] (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    (pick : ℕ → I) (f : ℕ → I → ℚ) (a : I → ℚ)
    (large : ∀ p ∈ P, ∀ i, padicNorm p (f p i) ≤ padicNorm p (f p (pick p)))
    (positive : ∀ p ∈ P, 0 < padicNorm p (f p (pick p))) :
    ∃ x : I → ℤ,
      (∀ i, 1 ≤ |x i| ∧ |x i| ≤ ↑(∏ p ∈ P, p)) ∧
      (∑ i, |a i|) ≤ (∑ i, a i * x i) ∧
      (∀ p ∈ P, padicNorm p (∑ i, f p i * x i) = padicNorm p (f p (pick p))) :=
  simultaneous_selection P prime pick f a large positive

example (B : Bounds) (doubling : ∀ n, (2:ℝ)^n ≤ B.H (3*n)) :
    0 < B.rate ∧
    Tendsto (fun n : ℕ => B.H n ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp B.rate)) ∧
    Tendsto (fun n : ℕ => B.U n ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp B.rate)) :=
  ⟨B.rate_pos doubling, B.tendsto_root B.H (fun _ => le_rfl) B.relax,
   B.tendsto_root B.U B.relax (fun _ => le_rfl)⟩

example (B : Bounds) (n t k : ℕ) (budget : n + t ≤ k) (used : 0 < t)
    (growth : 0 < B.rate) {h : ℝ} (pos : 0 < h) (height : h ≤ t * (B.H n)^2) :
    Real.log h ≤ 2 * (k * B.rate + (B.b * B.rate - Real.log B.c)) - Real.log (2 * B.rate) :=
  B.terminal_cost n t k budget used growth pos height

example {A B : ℤ} (hB : 0 < B) (hAB : B < A) (cop : IsCoprime A B)
    (m : ℕ) (n : ℤ) (hn : 0 ≤ n) (bound : n ≤ A ^ m) :
    ∃ d : ℕ → ℤ, (∀ i ≤ m, |d i| ≤ 1 + (A - 1) * B) ∧
      (∑ i ∈ range (m + 1), d i * A ^ i * B ^ (m - i)) = n :=
  Carries.bounded_digits hB hAB cop m n hn bound

example (x : Transfer.State) :
    Sites.scaledBlock x = Sites.scaleState 9 (Transfer.step x) :=
  Sites.transfer_matrix x

example (n : ℕ) : (Transfer.value (n+1)).den = 64 * 256 ^ n :=
  Transfer.denominator n

example {J A E S : Type} (env : Envelope J A E S)
    (V : Box J → S → Prop) (K C : ℝ) (pos : 0 < K)
    (empty : ∀ v h, V v h → env.F [] v * env.G [] h ≤ C)
    (closed : ∀ v h, V v h → ∀ l e,
      Covered (fun u => ∃ h', V u h' ∧ env.wider (env.next l h) h')
        (scale (env.factor l h / K) (env.map l e v)))
    (w : List A) (v : Box J) (h : S) (hv : V v h) :
    env.F w v * env.G w h ≤ C * K^w.length :=
  env.upper_bound V K C pos empty closed w v h hv

open Real in
example (k n : ℕ) (r θ : ℝ) (hr : 4 ≤ r) :
    (r - 1) * |cos ((k + 2 * (n:ℝ)) * θ) - cos (k * θ)| ≤
      2 * (r ^ n - 1) * (k + 1) * (1 - cos θ ^ 2) :=
  Delay.curved k n r θ hr
