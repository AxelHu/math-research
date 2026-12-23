import CutOverlaps.PlaceSelectBalanceLower
import CutOverlaps.PlaceSelectBalanceGap
import CutOverlaps.PlaceSelectBalanceSplit

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

def even (ε : ℝ) (x : List A) :=
  ∀ j ≤ x.length, ∀ a : A, |((x.take j).count a : ℝ) - freq x a * j| ≤ ε * x.length

def tag (n : ℕ) (ε : ℝ) (x : List A) (t : Fin (n+1) × (A → Fin (n+1))) :=
  t.1.val ≤ x.length ∧ label n (x.take t.1.val) t.2 ∧
    ∃ a : A, ε * x.length < |((x.take t.1.val).count a : ℝ) - freq x a * t.1.val|

theorem tag_of_bad {ε : ℝ} (len : u.length = n) (bad : ¬ even ε u) :
    ∃ t, tag n ε u t := by
  unfold even at bad
  push Not at bad
  obtain ⟨j,small,a,high⟩ := bad
  obtain ⟨b,e⟩ := fit (w := u.take j) (n:=n) (by rw [List.length_take,len];omega)
  exact ⟨(⟨j,by omega⟩,b),small,e,a,high⟩

variable [Fintype A]

theorem Pool.bad (h : Pool F W w) {ε : ℝ} (pos : 0 < ε) (B : Finset (List A))
    (sub : B ⊆ W) (many : W.card ≤ 2 * B.card) (all : ∀ x ∈ B, ¬ even ε x) :
    ∃ V u j, Pool F V u ∧ u.Perm w ∧
      (W.card:ℝ) ≤ loss (Fintype.card A) w.length * V.card ∧
      (∀ x ∈ V, (x.take j).Perm (u.take j)) ∧
      ε^2 * u.length ≤ energy (u.take j) + energy (u.drop j) - energy u := by
  obtain ⟨t,V,sv,kind,count⟩ := charge B (fun _ => 1) (tag w.length ε)
    (fun x hx => tag_of_bad (h.same x (sub hx)).length_eq (all x hx))
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at count
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at count
  have k : (W.card:ℝ) ≤ loss (Fintype.card A) w.length * V.card := by
    calc
      _ ≤ 2 * (B.card:ℝ) := by exact_mod_cast many
      _ ≤ _ := by rw [loss,pow_succ']; linarith
  have nz : V.Nonempty := by
    by_contra! e
    simp [e] at k
    exact h.live.ne_empty k
  obtain ⟨u,hu⟩ := nz
  obtain ⟨small,typ,a,high⟩ := kind u hu
  have p := h.same _ (sub (sv hu))
  refine ⟨V,u,t.1.val,⟨⟨u,hu⟩,h.inj.mono (sv.trans sub),
    fun x hx => (h.same x (sub (sv hx))).trans p.symm⟩,p,k,?_,?_⟩
  · exact fun x hx => perm (kind x hx).2.1 typ
  have g := gap (u:=u.take t.1.val) (v:=u.drop t.1.val) (a:=a) pos
  rw [List.take_append_drop,List.length_take,min_eq_left small] at g
  exact g high

end Balance

end CutOverlaps.History.Sets.Guard
