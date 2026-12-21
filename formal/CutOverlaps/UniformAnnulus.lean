import CutOverlaps.WordIndex
import CutOverlaps.CodingInCore
import CutOverlaps.PlaneBands

/-! The dyadic rank is chosen from the derivative of the word
at a single fixed point. One annulus works for all layer lengths
and all words of length at most T times the layer length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Distortion
open Components Phase Angles

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    [CompactSpace I] {x : 𝕜}

theorem Data.annulus (d : Data g Z) (s : Presentation r.inner K)
    (sub : Z ⊆ I) (hx : x ∈ Z) (T : ℕ) :
    ∃ R : ℕ, ∀ l L : ℕ, l ≤ T*L → Annulus s (rank (l := l) g x) L R := by
  obtain ⟨D,big⟩ := exists_nat_gt (Real.log d.C / Real.log 2)
  have h := (div_lt_iff₀ two_pos).mp big
  obtain ⟨R,large⟩ := exists_nat_gt (max (2*d.maximum) ((D:ℝ)*T))
  have one : 2*d.maximum ≤ R := (le_max_left _ _).trans large.le
  have two : D*T ≤ R := by
    exact_mod_cast (show (D:ℝ)*T ≤ R from (le_max_right _ _).trans large.le)
  have up : d.maximum ≤ R := by linarith only [one,d.large]
  have coded (y : Path A) := in_core s d.compact ⟨x,hx⟩ sub d.forward y
  refine ⟨R,fun l L len => ⟨?_,?_,?_⟩⟩
  · intro G
    exact (d.index_range h.le G hx).trans ((Nat.mul_le_mul_left D len).trans
      (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right L two))
  · intro y G
    exact (d.normalized G hx (coded y)).1.trans up
  intro y G
  exact (d.normalized G hx (coded y)).2.trans (mul_le_mul_of_nonneg_right one (norm_nonneg _))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def Standard (f : Angles.Readout 𝕜 K) (s : Presentation r.inner K) : Prop :=
  ∀ {l L R B : ℕ} {v : Word A l → ℕ}, Annulus s v L R → 0 < L →
    4*(R+1) ≤ B → Bands f s v L B

omit [Fintype A] [CompactSpace I] in
theorem standard_line (s : Presentation r.inner Unit) : Standard (modulus 𝕜) s :=
  fun h pos slack => h.line (by norm_num) pos slack

omit [Fintype A] in
theorem standard_plane {g : A → ℂ → ℂ} {I J : Set ℂ} {r : RegularSystem g I J}
    (s : Presentation r.inner Bool) : Standard polar s :=
  fun h pos slack => h.plane pos slack

omit [BorelSpace 𝕜] in
theorem Data.bands (d : Data g Z) (s : Presentation r.inner K)
    (sub : Z ⊆ I) (hx : x ∈ Z) {f : Angles.Readout 𝕜 K}
    (standard : Standard f s) (T : ℕ) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ l L : ℕ, l ≤ T*L → 0 < L →
      Bands f s (rank (l := l) g x) L B := by
  obtain ⟨R,ann⟩ := d.annulus s sub hx T
  exact ⟨4*(R+1),fun _ big l L len pos => standard (ann l L len) pos big⟩

end CutOverlaps.Distortion
