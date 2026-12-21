import CutOverlaps.SiteMass

/-! Exact test probabilities under the site law. Conditioning
costs no factor in the success exponents because the same gate
occurs on both sides of each inequality. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles.Draw
open Grid Guarded Phase

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K]
    {p : Process A} {n k m l M : ℕ} {c : ℕ → ℤ} {S : Set (Path A)} {β ε : ℝ}
    (s : Draw p c k S m l β) (hp : p.Positive)

include s hp in
theorem site_price (u : Word A n) (H : Word A m) (E : Set (Path A)) :
    (site p c k S n H).real (wordEvent u ∩ E) * wordProb p H =
      (testLaw p c k S n).real (E ∩ pairWord u H) := by
  have pos : 0 < wordProb p H := p.cylinder_pos hp H
  rw [site,conditional_real _ (cylinder_measurable n H),s.gate_mass n H,
    div_mul_cancel₀ _ pos.ne']
  exact congrArg _ (show cylinder n H ∩ (wordEvent u ∩ E) = E ∩ pairWord u H by
    unfold pairWord; tauto_set)

variable (d : Coding A K) (M : ℕ) (u : Word A n) (H : Word A m) (e : Children p l β)

include hp in
theorem true_site : β * wordProb p u ≤
    (site p c k S n H).real (wordEvent u ∩ s.accept d 0 M u H e) := by
  apply le_of_mul_le_mul_right _ (show 0 < wordProb p H from p.cylinder_pos hp H)
  rw [s.site_price hp,mul_assoc,←s.row_mass]
  exact s.true_success d 0 M u H e

include hp in
theorem false_site (v : Word A n) (nn : 0 ≤ ε)
    (cost : s.ListedCells d 0 M u H e v ε) :
    (site p c k S n H).real (wordEvent v ∩ s.accept d 0 M u H e) ≤ ε * wordProb p v := by
  apply le_of_mul_le_mul_right _ (show 0 < wordProb p H from p.cylinder_pos hp H)
  rw [s.site_price hp,mul_assoc,←s.row_mass]
  exact s.false_success d 0 M u H e v nn cost

def copies (s : Draw p c k S m l β) (hp : p.Positive) {J : Type*} (n : ℕ) (H : J → Word A m) :
    Signal.Copies p.law (words A n) J where
  site i := Guarded.site p c k S n (H i)
  prob i := s.site_prob hp n (H i)
  same i _ mem := s.site_same hp n (H i) mem

def readings (n : ℕ) :=
  (observed d 0 n m l M).pair (Cells.flag (s.flag n) (s.flag_measurable n))

end CutOverlaps.Angles.Draw
