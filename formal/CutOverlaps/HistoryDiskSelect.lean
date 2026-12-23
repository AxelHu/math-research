import CutOverlaps.HistoryDiskWindow

/-! Sampling the short slot first determines the degree, the
markers and the supplementary precision. The exterior budget
enters only in the last suffix test. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

namespace Ground
variable (p : Ground F K D I V i q)
include p

local notation "W" => RealMultipliers.word φ
variable {δ : ℝ} {x y γ : ℂ}

variable {d L s b m J E U : ℕ} {ρ : ℝ} {κ : ℕ → ℕ}

theorem windows {B : Fin s → List A} {j P : ℕ} {M : ℝ}
    (growth : ∃ v : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ v*κ m)
    (len : ∀ i, (B i).length = J) (width : ∀ m : ℕ, 0 < m → ∀ u : List A,
      u.length ≤ b*m → closedBall (W u 0) (period (P*m)) ⊆ W u '' I)
    (read : Circle.Detects (fun i => p.mark (B i)) d j M)
    (pd : 0 < d) (hd : d ≤ L)
    (early : ∀ᶠ m : ℕ in atTop, ‖q^(κ m)‖^d ≤ period ((E+1+1)*m))
    (late : ∀ᶠ m : ℕ in atTop, ‖q^(κ m)‖^L ≤ period ((Circle.fine j E P+1)*m))
    (H : ℕ) :
    ∃ U : ℕ, ∀ᶠ m : ℕ in atTop,
      Nonempty (Window φ I (List.replicate (κ m) i) B m b E H U) := by
  obtain ⟨ρ,pr,dec⟩ := p.decoding read hd width E
  obtain ⟨δ,pos,T,step⟩ := p.step growth pd hd pr early late b J
  obtain ⟨U,cmp⟩ := p.cancel growth H T
  refine ⟨U,?_⟩
  filter_upwards [dec,step,cmp,p.tag_rate pos (b+1),eventually_ge_atTop J]
    with m decode go cancel tag jm
  obtain ⟨stamp,ok⟩ := tag
  let a := List.replicate (κ m) i
  let e := p.relation a B d L ρ (period ((E+1)*m)) (period (Circle.fine j E P*m))
  refine ⟨e,fun i u => stamp (B i ++ u),?_,fun {X J} Z R => decode a X J Z R,?_⟩
  · intro k u t _
    exact Circle.idle (p.stays _) pr.le (period_pos _).le (period_pos _).le
  intro N ge t x y u v S lu lv bound close same t' eq
  have et : t' = t := Fin.ext eq
  subst t'
  have size (w : List A) (h : (w ++ a).length ≤ b*m) :
      (B t ++ w).length ≤ (b+1)*m := by
    rw [List.length_append,len,Nat.add_mul,Nat.one_mul]
    rw [List.length_append] at h
    omega
  have km : κ m ≤ b*m := by
    simp only [List.length_append,List.length_replicate] at lu
    omega
  refine go km (B t) x y u v (len t) (ok _ _ (size u lu) (size v lv) same) ?_
  exact cancel N ge (x ++ (a ++ (B t ++ u))) (y ++ (a ++ (B t ++ v))) S bound close

end Ground

end CutOverlaps.History.Disks
