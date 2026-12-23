import CutOverlaps.HistoryJetWords
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Produce the existing distortion constants on any invariant
compact real interval, including a small enlargement of [0,1]. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open MobiusOverlaps.Cuts Components Distortion

variable {A : Type*} {F : A → ℝ → ℝ} {I : Set ℝ} (d : Data F I)
    (an : ∀ i, AnalyticOnNhd ℝ (F i) I)
variable {a b y : ℝ}

theorem secant (hf : DifferentiableOn ℝ f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ t ∈ Icc a b, f y - f x = deriv f t * (y-x) := by
  have ordered (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (lt : u < v) :
      ∃ t ∈ Icc a b, f v - f u = deriv f t * (v-u) := by
    have sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have h := hf.mono sub
    obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f lt h.continuousOn (h.mono Ioo_subset_Icc_self)
    exact ⟨t,sub (Ioo_subset_Icc_self ht),(eq_div_iff (sub_ne_zero.mpr lt.ne')).mp e |>.symm⟩
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact ordered x y hx hy lt
  · exact ⟨x,hx,by simp⟩
  obtain ⟨z,hz,e⟩ := ordered y x hy hx gt
  exact ⟨z,hz,by linear_combination -e⟩

theorem data [Fintype A] (fw : ∀ i, MapsTo (F i) (Icc a b) (Icc a b))
    (hol : ∀ i, AnalyticOnNhd ℝ (F i) (Icc a b))
    (der : ∀ i, ∀ x ∈ Icc a b, |deriv (F i) x| ∈ Ioo (0:ℝ) 1) :
    Nonempty (Data F (Icc a b)) := by
  have step (i) (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (ne : x ≠ y) :
      0 < dist (F i x) (F i y) ∧ dist (F i x) (F i y) < dist x y := by
    obtain ⟨z,hz,e⟩ := secant (hol i).differentiableOn hy hx
    have p := dist_pos.mpr ne
    rw [Real.dist_eq] at p
    rw [Real.dist_eq,Real.dist_eq,e,abs_mul]
    exact ⟨mul_pos (der i z hz).1 p,mul_lt_of_lt_one_left p (der i z hz).2⟩
  have inj (i) : InjOn (F i) (Icc a b) := by
    intro x hx y hy eq
    exact by_contra fun ne => (dist_pos.mp (step i x hx y hy ne).1) eq
  obtain ⟨C,ρ,pos,lt,bound⟩ := Distortion.common (g := F) fun i =>
    Distortion.uniform_secant isCompact_Icc (hol i)
      (fun x hx => by rw [Real.norm_eq_abs]; exact der i x hx)
      (inj i) (fun x hx y hy ne => (step i x hx y hy ne).2)
  exact ⟨⟨C,pos,ρ,lt,isCompact_Icc,fw,fun i x hx => (hol i x hx).differentiableAt,bound⟩⟩

end CutOverlaps.History.Jet
