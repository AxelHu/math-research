import TrigonometricGaps.Line
import TrigonometricGaps.Laplace

/-!
The central Laplace integral and its translates to heights ±L.
The same rational operation acts on all three lines at once.
-/

noncomputable section
open Set MeasureTheory

namespace TrigonometricGaps.Exchange

def strip (L t : ℝ) : Prop := t = 0 ∨ |t| = L

def Ready (μ : Measure ℝ) (b L : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ t, strip L t → Regular μ t b f

def combine (ε : ℝ) (c p m : ℂ) : ℂ := c + (ε : ℂ) / 2 * (p + m)

def mix (μ : Measure ℝ) (L ε : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  combine ε (line μ 0 f x) (line μ L f x) (line μ (-L) f x)

def density (L ε : ℝ) (f : ℂ → ℂ) (x u : ℝ) : ℂ :=
  combine ε (sample 0 f x u) (sample L f x u) (sample (-L) f x u)

variable {μ : Measure ℝ} {f : ℂ → ℂ} {t b L j s n ε : ℝ}

theorem middle (L : ℝ) : strip L 0 := Or.inl rfl
theorem upper (hL : 0 < L) : strip L L := Or.inr (abs_of_pos hL)
theorem lower (hL : 0 < L) : strip L (-L) := Or.inr (by rw [abs_neg, abs_of_pos hL])

theorem off (ht : strip L t) (hn : 0 < |n|) (hn' : |n| < L) : t ≠ n := by
  rintro rfl
  rcases ht with h | h
  · simp [h] at hn
  · exact hn'.ne h

private theorem sample_one (t x u : ℝ) :
    sample t (fun _ => 1) x u = wave t x * (Real.exp (u*x) : ℂ) := by
  simp only [sample, point, wave, add_mul, Complex.exp_add, one_mul, Complex.ofReal_exp,
    Complex.ofReal_mul]
  exact mul_comm _ _

theorem ready_one (h : ∀ x ∈ Ioo (-b) b, Integrable (fun u => Real.exp (u*x)) μ)
    (L : ℝ) : Ready μ b L (fun _ => 1) := by
  intro t _ x hx
  have e : sample t (fun _ => 1) x = fun u => wave t x * (Real.exp (u*x) : ℂ) :=
    funext (sample_one t x)
  rw [e]
  exact (h x hx).ofReal.const_mul _

private theorem line_one (μ : Measure ℝ) (t x : ℝ) :
    line μ t (fun _ => 1) x = wave t x * (↑(∫ u, Real.exp (u*x) ∂μ) : ℂ) := by
  unfold line
  simp_rw [sample_one]
  rw [pull, integral_complex_ofReal]

theorem mix_one (μ : Measure ℝ) (L ε x : ℝ) :
    mix μ L ε (fun _ => 1) x =
      ((1 + ε * Real.cos (L*x) : ℝ) : ℂ) * (↑(∫ u, Real.exp (u*x) ∂μ) : ℂ) := by
  have e : wave L x + wave (-L) x = 2 * (Real.cos (L*x) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
    unfold wave pole
    push_cast
    rw [show (L : ℂ) * Complex.I * x = L * (x : ℂ) * Complex.I by ring,
      show -(L : ℂ) * Complex.I * x = -(L * (x : ℂ)) * Complex.I by ring]
    ring
  unfold mix combine
  rw [line_one, line_one, line_one, show wave 0 x = 1 by simp [wave, pole],
    ← add_mul, e]
  push_cast
  ring

theorem Ready.density_integrable (hr : Ready μ b L f) (hL : 0 < L)
    (ε : ℝ) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    Integrable (density L ε f x) μ :=
  (hr _ (middle L) x hx).add (((hr _ (upper hL) x hx).add
    (hr _ (lower hL) x hx)).const_mul ((ε : ℂ) / 2))

theorem Ready.integral_eq (hr : Ready μ b L f) (hL : 0 < L)
    (ε : ℝ) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    (∫ u, density L ε f x u ∂μ) = mix μ L ε f x := by
  have hi : Integrable (fun u => sample L f x u + sample (-L) f x u) μ :=
    (hr _ (upper hL) x hx).add (hr _ (lower hL) x hx)
  unfold density mix line combine
  rw [integral_add (hr _ (middle L) x hx) (hi.const_mul _), pull,
    integral_add (hr _ (upper hL) x hx) (hr _ (lower hL) x hx)]

theorem Ready.resolves (hr : Ready μ b L f) (ε : ℝ) (hn : 0 < |n|) (hn' : |n| < L) :
    Resolves b n (mix μ L ε f) (mix μ L ε (fraction n f)) := by
  have hL := hn.trans hn'
  have h (t : ℝ) (ht : strip L t) := (hr t ht).resolves (off ht hn hn')
  exact (h 0 (middle L)).add (((h L (upper hL)).add
    (h (-L) (lower hL))).mul ((ε : ℂ) / 2))

theorem Ready.next (hr : Ready μ b L f) (hj : 0 < j) (hj' : j < L) (s : ℝ) :
    Ready μ b L (move j s f) := by
  intro t ht
  apply (hr t ht).next
  · exact off ht (by simpa [abs_of_pos hj]) (by simpa [abs_of_pos hj])
  · exact off ht (by simpa [abs_of_pos hj]) (by simpa [abs_of_pos hj])

theorem Ready.mix_next (hr : Ready μ b L f) (hj : 0 < j) (hj' : j < L)
    (s ε : ℝ) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    mix μ L ε (move j s f) x = mix μ L ε f x + residue j s *
      (mix μ L ε (fraction j f) x - mix μ L ε (fraction (-j) f) x) := by
  have hL := hj.trans hj'
  have h (t : ℝ) (ht : strip L t) := (hr t ht).line_next
    (off (n := j) ht (by simpa [abs_of_pos hj]) (by simpa [abs_of_pos hj]))
    (off (n := -j) ht (by simpa [abs_of_pos hj]) (by simpa [abs_of_pos hj])) s x hx
  unfold mix combine
  rw [h 0 (middle L), h L (upper hL), h (-L) (lower hL)]
  ring

/-- Spectral information about the Laplace integral on the open arc. -/
def Realizes (μ : Measure ℝ) (b L ε : ℝ) (A : Set ℝ) (strict : Prop) : Prop :=
  ∃ f, Ready μ b L f ∧ Dominates L f strict ∧
    ∃ Q, Band A Q ∧ EqOn (mix μ L ε f) Q (Ioo (-b) b)

theorem Realizes.step {A : Set ℝ} {p : Prop}
    (h : Realizes μ b L ε A p) (hb : 0 < b) (hj : 0 < j) (hs : j < s)
    (hs' : s < L) (ha : j ∉ A) :
    Realizes μ b L ε (insert j (A \ {s})) True := by
  obtain ⟨f, hr, hd, Q, hQ, he⟩ := h
  have hj' := hs.trans hs'
  have h₁ := hr.resolves (n := j) ε (by simpa [abs_of_pos hj]) (by simpa [abs_of_pos hj])
  have h₂ := hr.resolves (n := -j) ε (by simpa [abs_of_pos hj]) (by simpa [abs_of_pos hj])
  obtain ⟨q, hq, eq⟩ := exchange (s := s) hb hj ha hQ (h₁.replace he) (h₂.replace he)
  refine ⟨move j s f, hr.next hj hj' s, hd.next hj hs hs', q, hq, ?_⟩
  intro x hx
  rw [hr.mix_next hj hj' s ε hx, he hx]
  exact eq hx

end TrigonometricGaps.Exchange
