import PairedEntropy.Trees

/-! Pay at the terminal cell before revealing the initial cell. Angular blocks can have unrelated roots. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


/-- f includes the prior as part of every history. The excess event is evaluated
under μ only on E, prior to selecting a terminal posterior. -/
structure Terminal {Ω I F : Type*} [Fintype Ω] [Fintype I]
    (μ : Law Ω) (E : Ω → Prop) (prior : Ω → F) (f : ℕ → Ω → I)
    (J : ℕ) (root A e : ℝ) : Prop where
  root_nonneg : 0 ≤ root
  gain_nonneg : 0 ≤ A
  refines : Refines prior (f 0)
  branches : branching prior (f 0) root
  exceptional : μ.mass (over μ E prior (f J) A) ≤ e

variable {F G : Type*} [Fintype F] [Fintype G]

variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] {J l m : ℕ}
  (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

theorem terminal_lower (ν μ : Law Ω) (hac : ν.Dominated μ) (E : Ω → Prop)
    (hf : ∀ x, 0 < ν.w x → E x) {D : ℝ} (hd : 0 ≤ D) (hb : ∀ S, ν.mass S ≤ D * μ.mass S)
    {f : ℕ → Ω → I} (hn : Nested f J) (prior : Ω → F) {root B e : ℝ}
    (h : Terminal μ E prior f J root B e) :
    B - root - ν.kl μ - D*(B*e) ≤ increase ν (f 0) (f J) := by
  have h₀ := endpoint ν μ hac hf (h.refines.trans (hn 0 J (Nat.zero_le J) le_rfl))
    h.gain_nonneg hd hb h.exceptional
  have h₁ := increase_capacity ν h.root_nonneg h.refines h.branches
  unfold increase at *
  linarith only [h₀,h₁]

theorem spatial_lower (hd : 0 < T.delta) (prior : Ω → F)
    {root X e B D : ℝ} (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (hD : 0 ≤ D) (hf : Fanout T.cell J (exp D))
    (h : Terminal T.μ T.E prior T.cell J root X e) :
    X - root - ((J:ℝ)-↑(l*m:ℕ))*D - (T.law hd).kl T.μ - (B/T.delta)*(X*e)
      ≤ HX A (T.law hd) T.cell := by
  have ht := terminal_lower _ _ (T.ac hd) T.E (fun _ hx => T.supported hd hx)
    (div_nonneg hB.le hd.le) (T.mass_control hd hb) T.nested prior h
  linarith only [sum_spatial T A (T.law hd) hD hf, ht]

theorem angular_lower (hd : 0 < T.delta) (prior : ℕ → Ω → G)
    {root Z e B D : ℝ} (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (hy : Angular Y l m D)
    (h : ∀ i < l, Terminal T.μ T.E (prior i) (Y i) m root Z e) :
    (l:ℝ)*(Z-root-(T.law hd).kl T.μ-(B/T.delta)*(Z*e)) ≤ HY (T.law hd) Y l m := by
  rw [sum_angles]
  have ht := sum_le_sum (s:=range l) fun i hi =>
    terminal_lower _ _ (T.ac hd) T.E (fun _ hx => T.supported hd hx)
      (div_nonneg hB.le hd.le) (T.mass_control hd hb)
      (hy.nested i (mem_range.mp hi)) (prior i) (h i (mem_range.mp hi))
  rwa [sum_const,card_range,nsmul_eq_mul] at ht

end PairedEntropy
