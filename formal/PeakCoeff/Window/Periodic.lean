import PeakCoeff.Window.Arc

/-! A Lipschitz function on a closed interval with matching endpoint
values extends periodically without increasing the Lipschitz constant. -/

noncomputable section
namespace PeakWindow
open Set

def Controlled (D : Set ℝ) (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, |f x - f y| ≤ K*|x-y|

theorem mod_lift {p : ℝ} (hp : 0<p) (a x : ℝ) :
    ∃ n : ℤ, x - toIcoMod hp a x = (n:ℝ)*p := by
  have he : toIcoMod hp a (toIcoMod hp a x)=toIcoMod hp a x :=
    (toIcoMod_eq_self hp).2 (toIcoMod_mem_Ico hp _ _)
  simpa only [zsmul_eq_mul] using (toIcoMod_eq_toIcoMod hp).mp he

theorem periodic_lipschitz {p a K : ℝ} {f : ℝ → ℝ}
    (hp : 0<p) (hk : 0≤K) (hf : Controlled (Icc a (a+p)) K f)
    (he : f a = f (a+p)) :
    ∃ F : ℝ → ℝ, Function.Periodic F p ∧
      (∀ x y, |F x - F y| ≤ K*|x-y|) ∧ ∀ x∈Icc a (a+p), F x=f x := by
  let r := toIcoMod hp a
  have hm (x : ℝ) : r x∈Icc a (a+p) := Ico_subset_Icc_self (toIcoMod_mem_Ico hp _ _)
  have hb (x y : ℝ) : |f (r x)-f (r y)| ≤ K*(r x-r y+p) := by
    have h₁ := hf (r x) (hm x) a ⟨le_rfl,by linarith⟩
    have h₂ := hf (a+p) ⟨by linarith,le_rfl⟩ (r y) (hm y)
    rw [abs_of_nonneg (sub_nonneg.mpr (hm x).1)] at h₁
    rw [←he,abs_of_nonneg (sub_nonneg.mpr (hm y).2)] at h₂
    linarith only [h₁,h₂,abs_sub_le (f (r x)) (f a) (f (r y))]
  refine ⟨fun x => f (r x),fun x => congrArg f (toIcoMod_add_right hp a x),?_,?_⟩
  · intro x y
    obtain ⟨m,hx⟩ := mod_lift hp a x
    obtain ⟨n,hy⟩ := mod_lift hp a y
    change x-r x=(m:ℝ)*p at hx
    change y-r y=(n:ℝ)*p at hy
    rcases lt_trichotomy m n with h|h|h
    · rw [abs_sub_comm (f (r x))]
      apply (hb y x).trans
      apply mul_le_mul_of_nonneg_left _ hk
      have hn : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n by omega)
      linarith only [hx,hy,mul_le_mul_of_nonneg_right hn hp.le,neg_le_abs (x-y)]
    · rw [h] at hx
      rw [show x-y=r x-r y by linarith only [hx,hy]]
      exact hf _ (hm x) _ (hm y)
    · apply (hb x y).trans
      apply mul_le_mul_of_nonneg_left _ hk
      have hn : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
      linarith only [hx,hy,mul_le_mul_of_nonneg_right hn hp.le,le_abs_self (x-y)]
  · rintro x ⟨hl,hu⟩
    rcases hu.eq_or_lt with h|h
    · subst x
      exact (congrArg f (toIcoMod_apply_right hp a)).trans he
    exact congrArg f ((toIcoMod_eq_self hp).2 ⟨hl,h⟩)

end PeakWindow
