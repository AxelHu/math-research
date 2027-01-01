import Slices.Coding

/-! # Factorization with the exact projected determinant -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Prefix

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}

def shifted (n : ℕ) (ω : ℕ → L) := fun k ↦ ω (k+n)

omit [Fintype L] in
lemma box_letter (h : ω ∈ box w) (i : Fin n) : ω i = w i := by
  change Escape.initial n ω = w at h
  exact congrFun h i

omit [Fintype L] in
lemma box_shift {v : Word L (n+1)} (h : ω ∈ box v) :
    (fun k ↦ ω (k+1)) ∈ box (Fin.tail v) := by
  change Escape.initial n _ = _
  funext i
  exact box_letter h i.succ

def linear (A : L → InvertibleMatrix I) (i : L) := (A i).val.toEuclideanLin

include hρ hl hA

lemma factor (ho : ω ∈ box w) (ht : τ ∈ box w) (b : L → Space I) :
    point (linear A) ω b - point (linear A) τ b =
    (matrices A w).val.toEuclideanLin
      (point (linear A) (shifted n ω) b - point (linear A) (shifted n τ) b) := by
  induction n generalizing ω τ with
  | zero =>
    rw [matrices,Units.val_one,realize_one]
    rfl
  | succ n ih =>
    have hs (z : ℕ → L) : shifted n (fun k ↦ z (k+1)) = shifted (n+1) z := by
      funext k
      simp only [shifted,Nat.add_assoc]
    have eq := ih (box_shift ho) (box_shift ht)
    rw [hs,hs] at eq
    have hh : ∀ i x, ‖linear A i x‖ ≤ ρ * ‖x‖ := hA
    have eu : ω 0 = w 0 := box_letter ho 0
    have ev : τ 0 = w 0 := box_letter ht 0
    rw [code_rule hρ hl hh ω,code_rule hρ hl hh τ,eu,ev,add_sub_add_right_eq_sub,
      ← map_sub,eq,matrices,Units.val_mul,realize_mul,LinearMap.comp_apply]
    rfl

end Prefix

section Section

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}

def pair (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (X : Frame I r) (ω τ : ℕ → L) :=
  X.read.comp (code hρ hl (A := linear A) hA ω - code hρ hl (A := linear A) hA τ)

include hρ hl hA

lemma pair_apply (X : Frame I r) (b : L → Space I) :
    pair hρ hl hA X ω τ b = position A b X ω - position A b X τ := by
  rw [pair,LinearMap.comp_apply,LinearMap.sub_apply,map_sub]
  rfl

theorem section_exists (hh : ρ < 1/2)
    (ho : ω ∈ box w) (ht : τ ∈ box w) (hne : ω n ≠ τ n) (X : Frame I r) :
    ∃ (T : Space (Fin r) →ₗ[ℝ] (L → Space I)) (G : Module.End ℝ (Space (Fin r))),
      (∀ z, pair hρ hl hA X ω τ (T z) = G z) ∧
      (∀ z, ‖z‖ ≤ margin ρ → ‖T z‖ ≤ 1) ∧ G.det = X.jacobian (matrices A w) := by
  have hne' : shifted n ω 0 ≠ shifted n τ 0 := by simpa [shifted]
  obtain ⟨U,hU,hb⟩ := right_inverse (A := linear A) hρ hl hA hh hne'
  let B := matrices A w
  let Z := X.evolve B
  refine ⟨U.comp Z.mat.toEuclideanLin,(X.stretch B).toEuclideanLin,?_,?_,?_⟩
  · intro z
    change X.read (point (linear A) ω (U _) - point (linear A) τ (U _)) = _
    rw [factor hρ hl hA ho ht,hU,X.read_step]
    change (X.stretch B).toEuclideanLin (Z.read (Z.mat.toEuclideanLin z)) = _
    rw [Z.map_back]
  · intro z hz
    apply hb
    rwa [Z.isometry]
  rw [realize_det,X.stretch_eq]

end Section

end Slices
end
