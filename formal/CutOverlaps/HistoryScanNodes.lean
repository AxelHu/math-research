import CutOverlaps.HistoryScanChoose

/-! A marker uses an initial power of the distinguished
generator followed by a second generator with a different
fixed point. The same law works for every finite degree. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

variable {s h D₀ : ℕ} {b : A}

def mark (i b : A) (s k : ℕ) :=
  List.replicate k i ++ List.replicate (s-k) b

def node (r z : ℂ) (D₀ : ℕ) (k : Fin D₀) := r^k.val*z

def Marker (φ : A → ℂ → ℂ) (K : Set ℂ) (b : A) (z : ℂ) :=
  z ∈ K ∧ z ≠ 0 ∧ φ b z = z

include g

theorem choose_marker : ∃ b z, Marker φ K b z := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨b,moves⟩ := F.moves 0 (g.base.core.sub g.base.zero)
  obtain ⟨z,⟨hz,fix⟩,_⟩ := (F.fixed_point [b] (by simp)).1
  have mem : z ∈ K := g.base.core.fixed ((mem_level F).mpr ⟨[b],rfl,rfl⟩)
    zero_lt_one hz ((read_word F [b] hz).trans fix)
  refine ⟨b,z,mem,?_,fix⟩
  rintro rfl
  exact moves fix

theorem distinct (nz : z ≠ 0) (D₀ : ℕ) : Function.Injective (node r z D₀) := by
  intro x y same
  have eq := mul_right_cancel₀ nz (show r^x.val*z = r^y.val*z from same)
  have n := congrArg norm eq
  rw [norm_pow,norm_pow] at n
  exact Fin.ext ((pow_right_strictAnti₀ g.base.pos g.base.small).injective n)

variable (q : Marker φ K b z)
include q

theorem Marker.location (k : Fin D₀) : node r z D₀ k ∈ I := by
  rw [node,←g.anchor _ (g.base.core.sub q.1)]
  exact g.stays _ (interior_subset (g.base.sub q.1))

omit g [Fintype A] in
theorem Marker.fixed (n : ℕ) : W (List.replicate n b) z = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,RealMultipliers.word,Function.comp_apply,ih,q.2.2]

theorem Marker.at_point (s : ℕ) (k : Fin D₀) :
    W (mark i b s k.val) z = node r z D₀ k := by
  rw [mark,RealMultipliers.word_append,Function.comp_apply,q.fixed,g.anchor _ (g.base.core.sub q.1)]
  rfl

end Frame

end CutOverlaps.History.Sets.Scan
