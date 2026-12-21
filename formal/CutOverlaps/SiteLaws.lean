import CutOverlaps.SiteSlopes

/-! Fill unused small indices with a valid experiment. This
keeps the conditioning uniform even outside the tail on which
testing and length assertions are used. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase

variable {A K 𝕜 : Type*} [RCLike 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    [CompactSpace I] {s : Presentation r.inner K}
    {z : I} {p : Process A} {q k m R : ℕ} {κ β γ u a b t : ℝ}

structure Trial (p : Process A) (k m : ℕ) (κ β : ℝ) where
  c : ℕ → ℤ
  S : Set (Path A)
  l : ℕ
  M : ℕ
  w : Draw p c k S m l β
  paid : κ ≤ (p.reference c (k+1)).real S

def Suitable (s : Presentation r.inner K) (p : Process A) (z : I) (R n : ℕ)
    (u a b γ t : ℝ) (H : Fin q → Word A m) (trial : Trial p k m κ β) : Prop :=
  m+trial.l ≤ Signal.linearLevel t n ∧ Listed s p z R n u a b γ trial.w H trial.M

variable {Ω : Type*}

theorem schedule {Good : ℕ → Ω → Prop}
    (event : ∀ᶠ n : ℕ in atTop, ∃ y, Good n y) :
    ∃ f : ℕ → Ω, ∀ᶠ n : ℕ in atTop, Good n (f n) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp event
  choose f good using h
  refine ⟨fun n => f (max N n) (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have valid := good (max N n) (le_max_left _ _)
  exact (show ∀ y, Good (max N n) y → Good n y by rw [max_eq_right hn]; simp) _ valid

theorem plans (choices : ∀ R : ℕ, 0 < R → ∀ u a b : ℝ,
    0 < u → u < 1 → s.lyapunov p < a → a < b →
    ∃ (q m k : ℕ) (H : Fin q → Word A m) (κ γ β t : ℝ),
      0 < κ ∧ 0 < γ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < t ∧ s.lyapunov p+t*(s.lyapunov p+1) < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ q : Trial p k m κ β, Suitable s p z R n u a b γ t H q) :
    Plans s p z := by
  intro R pos u a b pu lu lt gap
  obtain ⟨q,m,k,H,κ,γ,β,t,pk,pg,pb,cap,pt,time,ready⟩ := choices R pos u a b pu lu lt gap
  obtain ⟨q',good⟩ := schedule ready
  exact ⟨q,m,k,H,κ,γ,β,t,fun n => (q' n).c,fun n => (q' n).S,fun n => (q' n).l,
    fun n => (q' n).M,fun n => (q' n).w,pk,pg,pb,cap,pt,time,fun n => (q' n).paid,good⟩

end CutOverlaps.Guarded
