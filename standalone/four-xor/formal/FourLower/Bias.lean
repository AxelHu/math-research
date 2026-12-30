module

public import FourLower.Rounding

@[expose] public section

/-!
# Complex and sign bias

All four sites are local functions of their own readouts. Real targets
or real weighted targets save the final factor of two in rounding.
There is no assumption on pairwise independence in this step.
-/

noncomputable section

namespace FourLower

open Finset FourAnalysis
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] [Fintype X]
    (A B R S : X →+ W) (q : X → ℂ)

def values (P : (W → ℂ) → Prop) : Set ℝ :=
  {v | ∃ a b r s : W → ℂ, P a ∧ P b ∧ P r ∧ P s ∧ bias A B R S q a b r s = v}

def complexBias := sSup (values A B R S q Bounded)

def signBias := sSup (values A B R S q Signs)

omit [AddCommGroup W] in
theorem constant_signs : Signs (fun _ : W => 1) := fun _ => .inl rfl

theorem values_nonempty {P : (W → ℂ) → Prop} (hp : P (fun _ => 1)) :
    (values A B R S q P).Nonempty :=
  ⟨_,_,_,_,_,hp,hp,hp,hp,rfl⟩

theorem values_bdd {P : (W → ℂ) → Prop} (hp : ∀ f, P f → Bounded f) :
    BddAbove (values A B R S q P) := by
  refine ⟨𝔼 x, ‖q x‖, ?_⟩
  rintro _ ⟨a,b,r,s,ha,hb,hr,hs,rfl⟩
  refine (norm_mean_le _).trans (expect_le_expect fun x _ => ?_)
  have hrest := ((hp b hb).comp B).mul (((hp r hr).comp R).mul ((hp s hs).comp S))
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hp a ha (A x))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hrest x))

theorem le_complex {a b r s : W → ℂ} (ha : Bounded a) (hb : Bounded b)
    (hr : Bounded r) (hs : Bounded s) : bias A B R S q a b r s ≤ complexBias A B R S q :=
  le_csSup (values_bdd A B R S q (fun _ h => h)) ⟨a,b,r,s,ha,hb,hr,hs,rfl⟩

theorem le_sign {a b r s : W → ℂ} (ha : Signs a) (hb : Signs b) (hr : Signs r) (hs : Signs s) :
    bias A B R S q a b r s ≤ signBias A B R S q :=
  le_csSup (values_bdd A B R S q (fun _ h => Signs.bounded h)) ⟨a,b,r,s,ha,hb,hr,hs,rfl⟩

theorem complex_le {c : ℝ} (h : ∀ a b r s : W → ℂ, Bounded a → Bounded b → Bounded r →
    Bounded s → bias A B R S q a b r s ≤ c) : complexBias A B R S q ≤ c := by
  apply csSup_le (values_nonempty A B R S q constant_signs.bounded)
  rintro _ ⟨a,b,r,s,ha,hb,hr,hs,rfl⟩
  exact h a b r s ha hb hr hs

theorem sign_le_complex : signBias A B R S q ≤ complexBias A B R S q := by
  apply csSup_le (values_nonempty A B R S q constant_signs)
  rintro _ ⟨a,b,r,s,ha,hb,hr,hs,rfl⟩
  exact le_complex A B R S q ha.bounded hb.bounded hr.bounded hs.bounded

theorem rotate (a b r s : W → ℂ) : bias A B R S q a b r s = bias B R S A q b r s a := by
  unfold bias
  congr 1
  apply expect_congr rfl
  intro x _
  ring

variable [Fintype W]

theorem first_three {a b r : W → ℂ} (s : W → ℂ)
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) :
    ∃ a' b' r' : W → ℂ, Signs a' ∧ Signs b' ∧ Signs r' ∧
      bias A B R S q a b r s ≤ 8 * bias S A B R q s a' b' r' := by
  obtain ⟨a',ha',h1⟩ := round_one A (fun x => q x * (b (B x) * (r (R x) * s (S x)))) ha
  obtain ⟨b',hb',h2⟩ := round_one B (fun x => q x * (r (R x) * (s (S x) * a' (A x)))) hb
  obtain ⟨r',hr',h3⟩ := round_one R (fun x => q x * (s (S x) * (a' (A x) * b' (B x)))) hr
  change bias A B R S q a b r s ≤ 2 * bias A B R S q a' b r s at h1
  change bias B R S A q b r s a' ≤ 2 * bias B R S A q b' r s a' at h2
  change bias R S A B q r s a' b' ≤ 2 * bias R S A B q r' s a' b' at h3
  rw [rotate A B R S q a'] at h1
  rw [rotate B R S A q b'] at h2
  rw [rotate R S A B q r'] at h3
  exact ⟨a',b',r',ha',hb',hr',by linarith⟩

theorem round_real (hq : ∀ x, conj (q x) = q x)
    {a b r s : W → ℂ} (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    ∃ a' b' r' s' : W → ℂ, Signs a' ∧ Signs b' ∧ Signs r' ∧ Signs s' ∧
      bias A B R S q a b r s ≤ 8 * bias A B R S q a' b' r' s' := by
  obtain ⟨a',b',r',ha',hb',hr',h3⟩ := first_three A B R S q s ha hb hr
  let g := fun x => q x * (a' (A x) * (b' (B x) * r' (R x)))
  have hg (x) : conj (g x) = g x := by
    simp only [g,map_mul,hq,ha'.real,hb'.real,hr'.real]
  obtain ⟨s',hs',h4⟩ := round_last S g hg hs
  refine ⟨a',b',r',s',ha',hb',hr',hs',?_⟩
  rw [← rotate S A B R q s']
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))

theorem complex_le_eight (hq : ∀ x, conj (q x) = q x) :
    complexBias A B R S q ≤ 8 * signBias A B R S q := by
  apply complex_le
  intro a b r s ha hb hr hs
  obtain ⟨_,_,_,_,ha',hb',hr',hs',he⟩ := round_real A B R S q hq ha hb hr hs
  exact he.trans (mul_le_mul_of_nonneg_left (le_sign A B R S q ha' hb' hr' hs') (by norm_num))

theorem complex_le_sixteen : complexBias A B R S q ≤ 16 * signBias A B R S q := by
  apply complex_le
  intro a b r s ha hb hr hs
  obtain ⟨a',b',r',ha',hb',hr',h3⟩ := first_three A B R S q s ha hb hr
  obtain ⟨s',hs',h4⟩ := round_one S (fun x => q x * (a' (A x) * (b' (B x) * r' (R x)))) hs
  change bias S A B R q s a' b' r' ≤ 2 * bias S A B R q s' a' b' r' at h4
  rw [rotate S A B R q s'] at h4
  have h5 := le_sign A B R S q ha' hb' hr' hs'
  linarith

end FourLower
