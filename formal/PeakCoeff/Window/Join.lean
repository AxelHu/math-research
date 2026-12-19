import PeakCoeff.Window.BranchSum

/-! The scalar matching condition at -a is sufficient. Equal values
there yield both a Lipschitz function on the arc and its periodic
extension, with a strict inequality at every other preimage. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def paste (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x≤c then f x else g x

theorem paste_low {c x : ℝ} (f g : ℝ → ℝ) (h : x≤c) : paste c f g x=f x := if_pos h

theorem paste_high {c x : ℝ} {f g : ℝ → ℝ} (he : f c=g c) (h : c≤x) :
    paste c f g x=g x := by
  rcases h.eq_or_lt with rfl|h
  · exact (paste_low _ _ le_rfl).trans he
  exact if_neg h.not_ge

theorem paste_lip {s : ℕ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : SmallLip s f) (hg : SmallLip s g) (he : f c=g c) : SmallLip s (paste c f g) := by
  have h (x y : ℝ) (hx : x≤c) (hy : c≤y) :
      |paste c f g x-paste c f g y|≤rate s*|x-y| := by
    rw [paste_low _ _ hx,paste_high he hy]
    have h₁ := hf x c
    have h₂ := hg c y
    rw [abs_of_nonpos (sub_nonpos.mpr hx),he] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr hy)] at h₂
    rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith only [h₁,h₂,abs_sub_le (f x) (g c) (g y)]
  intro x y
  rcases le_total x c with hx|hx <;> rcases le_total y c with hy|hy
  · rw [paste_low _ _ hx,paste_low _ _ hy]
    exact hf _ _
  · exact h x y hx hy
  · rw [abs_sub_comm,abs_sub_comm x]
    exact h y x hy hx
  · rw [paste_high he hx,paste_high he hy]
    exact hg _ _

def Match (s : ℕ) (δ : ℝ) : Prop :=
  branchValue s δ (contact s) (-contact s) = branchValue s δ (-contact s) (-contact s)

def joined (s : ℕ) (δ : ℝ) := paste (-contact s)
  (branchValue s δ (contact s)) (branchValue s δ (-contact s))

variable {s : ℕ} {δ : ℝ} (hs : 3≤s) (he : Match s δ)
include hs he

theorem local_match : LocalBranch s δ (joined s δ) := by
  have hp := positive hs
  have hv := paste_lip (value_lip hs δ (contact s)) (value_lip hs δ (-contact s)) he
  refine ⟨fun x _ y _ => hv x y,?_,?_⟩
  · intro y hy
    have h₀ : contact s+(y+contact s)/(s:ℝ)=raise s y := by
      unfold raise
      apply (mul_left_inj' hp.ne').mp
      field_simp
      linarith only [contact_eq s]
    have hh := recursion hs δ (contact s) y rfl
    rw [h₀] at hh
    rw [joined,paste_low _ _ hy.2,hh,candidate,candidate,paste_high he (raise_range hs hy).1]
  · intro y hy
    have h₀ : -contact s+(y+ -contact s)/(s:ℝ)=pull s y := by
      unfold pull
      field_simp
      linarith only [contact_eq s]
    have hh := recursion hs δ (-contact s) y (cos_neg _)
    rw [h₀,neg_neg] at hh
    rw [joined,paste_high he hy.1,hh,candidate,candidate,paste_low _ _ (pull_range hs hy).2]

theorem global_match (hd : δ∈Icc 0 (π/4)) : ∃ V : ℝ → ℝ, Branch s δ V :=
  (local_match hs he).extension hs hd

end PeakWindow
