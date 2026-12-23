import CutOverlaps.PlaceSelectSplitWalk
import CutOverlaps.PlaceSelectSplitBalance

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

namespace Draw

include d in
theorem separated_join {p : Draw A} {q : p.X → Draw A}
    (hp : p.separated φ I) (hq : ∀ i, (q i).separated φ I)
    {u v : p.X} {s : (q u).X} {t : (q v).X}
    (hx : x ∈ I) (hy : y ∈ I)
    (e : run (p.word u ++ (q u).word s) x = run (p.word v ++ (q v).word t) y) :
    u = v ∧ HEq s t := by
  simp only [RealMultipliers.word_append,Function.comp_apply] at e
  obtain rfl := hp u v _ (d.stays _ hx) _ (d.stays _ hy) e
  have se := injective_word F _ (d.base.base (d.stays _ hx)) (d.base.base (d.stays _ hy)) e
  exact ⟨rfl,heq_of_eq (hq u s t x hx y hy se)⟩

include d in
theorem separated_append {p q : Draw A} (hp : p.separated φ I) (hq : q.separated φ I) :
    (p.append q).separated φ I := by
  rintro ⟨i,s⟩ ⟨j,t⟩ x hx y hy h
  have e := separated_join (d := d) (p := p) (q := fun _ => q) hp (fun _ => hq)
    (u := i) (v := j) (s := s) (t := t) hx hy h
  exact Prod.ext e.1 (eq_of_heq e.2)

end Draw

namespace Sep
variable (p : Sep d a)

theorem separated : p.toDraw.separated φ I := by
  intro i j x hx y hy h
  by_contra ne
  have g := p.gap i j ne x hx y hy
  rw [h,dist_self] at g
  exact (tolerance_pos _).not_ge g

theorem walk_disjoint (n k : ℕ) (U : List A) : (p.walk n U k).separated φ I := by
  induction k generalizing U with
  | zero => simp [walk,Draw.separated,Draw.unit]
  | succ k ih =>
    rw [walk]
    split
    · simp [Draw.separated,Draw.unit]
    rintro ⟨i,s⟩ ⟨j,t⟩ x hx y hy h
    have e := Draw.separated_join (d := d) (p := p.toDraw) (q := fun i => p.walk n (U ++ p.word i) k)
      p.separated (fun _ => ih _) (u := i) (v := j) (s := s) (t := t) hx hy h
    exact Sigma.ext e.1 e.2

theorem disjoint (n : ℕ) : (p.stop n).separated φ I := p.walk_disjoint n n []

end Sep
end Split

end CutOverlaps.History.Sets
