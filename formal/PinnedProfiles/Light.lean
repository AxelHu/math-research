import PinnedProfiles.Leaves

/-! The small-probability child test is predictable from its own next label. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I : Type*} [Fintype Ω] [Fintype I] (μ : Law Ω) (f : ℕ → Ω → I)

def light (p : ℝ) (i : ℕ) (x : Ω) : Prop :=
  μ.massAt (f (i+1)) x < p * μ.massAt (f i) x

omit [Fintype I] in
theorem light_ratio {p : ℝ} {i : ℕ} {x} (hx : 0 < μ.w x) :
    light μ f p i x ↔ μ.massAt (f (i+1)) x / μ.massAt (f i) x < p :=
  (div_lt_iff₀ (μ.massAt_pos _ hx)).symm

omit [Fintype I] in
theorem light_known {J : ℕ} (hn : Nested f J) (p : ℝ) {i : ℕ} (hi : i < J) :
    Known (f (i+1)) (light μ f p i) := by
  intro x y he
  unfold light Law.massAt
  rw [he,hn i (i+1) (Nat.le_succ i) hi x y he]

def Fanout (J : ℕ) (D : ℝ) : Prop :=
  ∀ i < J, ∀ a, ((reached (f (i+1)) (fun x => f i x = a)).card : ℝ) ≤ D

theorem light_cell {J : ℕ} {D p : ℝ} (hf : Fanout f J D) (hp : 0 ≤ p)
    {i} (hi : i < J) (a : I) :
    μ.mass (fun x => f i x = a ∧ light μ f p i x) ≤
      (D*p) * μ.mass (fun x => f i x = a) := by
  let A (x : Ω) := f i x = a ∧ light μ f p i x
  let s := reached (f (i+1)) A
  have hc : (s.card : ℝ) ≤ D := by
    refine le_trans ?_ (hf i hi a)
    exact_mod_cast card_le_card (reached_mono (f (i+1)) (A := A)
      (B := fun x => f i x = a) fun _ h => h.1)
  have h (c) (hc : c ∈ s) :
      μ.mass (fun x => f (i+1) x = c) ≤ p * μ.mass (fun x => f i x = a) := by
    obtain ⟨x,⟨ha,hx⟩,rfl⟩ := mem_reached.mp hc
    unfold light Law.massAt at hx
    rw [ha] at hx
    exact hx.le
  have ht := occupied_mass μ (f (i+1)) A s (fun x hx => mem_reached.mpr ⟨x,hx,rfl⟩) h
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hp (μ.mass_nonneg _)))

def manyLight (J : ℕ) (p e : ℝ) (x : Ω) : Prop :=
  e ≤ count (range J) (fun i => light μ f p i x)

theorem light_tail {J : ℕ} {D L : ℝ} (hn : Nested f J) (hf : Fanout f J D)
    (hd : 0 < D) (hl : 1 ≤ L) (e : ℝ) :
    μ.mass (manyLight μ f J (1/(D*L)) e) ≤ 2^J * (1/L) ^ e := by
  have hh : 0 < L := zero_lt_one.trans_le hl
  apply μ.chronological hn (light μ f (1/(D*L))) (by positivity) (one_div_le_one_div_of_le
      zero_lt_one hl |>.trans_eq (one_div_one))
  · intro i hi x y h
    rw [light_known μ f hn _ hi x y h]
    exact id
  · intro i hi a
    have ht := light_cell μ f hf (p := 1/(D*L)) (by positivity) hi a
    rwa [show D * (1/(D*L)) = 1/L by field_simp] at ht

end PinnedProfiles
