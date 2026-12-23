import CutOverlaps.PlaceSelectFree
import CutOverlaps.PlaceSelectWeight
import CutOverlaps.PlaceSelectStep

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

/-- A finite weighted list of signed lifts from the original
alphabet. The connector alphabet changes through the induction. -/
structure Sample (G : Finset Mat) where
  I : Type
  n : ℕ
  X : I → Mat
  U : Finset I
  w : I → ℝ
  short : ∀ i ∈ U, Short G n (X i)
  inj : Set.InjOn X ↑U
  nonneg : ∀ i ∈ U, 0 ≤ w i

variable {G D E H H' : Finset Mat} {d e : ℕ} {S : Set ℂ}

namespace Sample

def area (r : Sample G) : ℝ := ∑ i ∈ r.U, r.w i

def Allowed (r : Sample G) (D : Finset Mat) (S : Set ℂ) : Prop :=
  ∀ h ∈ positive D, ∀ i ∈ r.U, ∀ j ∈ r.U, Hit r.X r.U h i j →
    ∀ a b, ((r.X j)⁻¹*r.X i) a b ∈ S

def Wins (r : Sample G) (H : Finset Mat) (d : ℕ) : Prop :=
  ∃ V ⊆ r.U, ∃ h ∈ H,
    r.area ≤ loss r.n d * (∑ i ∈ V, r.w i) ∧
    Free r.X V h ∧
    (2 ≤ V.card → ∃ i j : ↥V, Independent (r.X i*h) (r.X j*h))

def part (r : Sample G) {U : Finset r.I} (sub : U ⊆ r.U) : Sample G where
  I := r.I
  n := r.n
  X := r.X
  U := U
  w := r.w
  short i h := r.short i (sub h)
  inj := r.inj.mono sub
  nonneg i h := r.nonneg i (sub h)

theorem pos (r : Sample G) : 0 ≤ r.area := Finset.sum_nonneg r.nonneg

theorem signed (r : Sample G) (g : ∀ Y ∈ G, Signed Y) (i : r.I) (hi : i ∈ r.U) :
    Signed (r.X i) := Signed.word g (r.short i hi).word

variable {r : Sample G}

theorem Wins.mono (h : r.Wins H d) (le : d ≤ e) (sub : H ⊆ H') : r.Wins H' e := by
  obtain ⟨V,k,x,hx,a,f,i⟩ := h
  exact ⟨V,k,x,sub hx,a.trans (mul_le_mul_of_nonneg_right (loss_mono _ le)
    (Finset.sum_nonneg fun _ hy => r.nonneg _ (k hy))),f,i⟩

theorem Wins.lift {U : Finset r.I} {sub : U ⊆ r.U}
    (h : (r.part sub).Wins H d) (a : r.area ≤ loss r.n e * (r.part sub).area) :
    r.Wins H (e+d) := by
  obtain ⟨V,k,x,hx,b,f,i⟩ := h
  refine ⟨V,Finset.Subset.trans k sub,x,hx,?_,f,i⟩
  rw [loss_add,mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (loss_nonneg _ _))

theorem Allowed.part {U : Finset r.I} (sub : U ⊆ r.U)
    (h : r.Allowed D S) (p : Step D E) : (r.part sub).Allowed E S :=
  fun _ hx _ hi _ hj t => h _ (p.pos hx) _ (sub hi) _ (sub hj) (Hit.mono sub t)

end Sample

def Solves (G D : Finset Mat) (S : Set ℂ) : Prop :=
  ∃ d : ℕ, ∃ H : Finset Mat, (∀ h ∈ H, h ∈ positive D) ∧
    ∀ r : Sample G, r.Allowed D S → r.Wins H d

end CutOverlaps.PlaceSelect
