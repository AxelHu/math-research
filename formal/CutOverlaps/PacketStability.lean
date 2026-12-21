import CutOverlaps.PacketIncrement

/-! A translation or an independent extra summand has a bounded
adverse effect on an entire entropy increment, regardless of its width. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
variable [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
variable (A B : F → Space K)

theorem sum_carry (M : ℕ) :
    entropy P Set.univ (observation M (fun x => A x+B x))
      ((label A).pair (observation M B)) ≤ Fintype.card K := by
  apply binary_price P _ _
    (fun x b l => mesh (2^M) (A x) l + mesh (2^M) (B x) l + if b l then 1 else 0)
    (fun x => flags (2^M) (A x) (B x))
  intro x y hy
  have h₁ : A y = A x := hy.1
  have h₂ : mesh (2^M) (B y) = mesh (2^M) (B x) := hy.2
  funext l
  rw [←h₂,←h₁,show (A y + B y).ofLp = (A y).ofLp + (B y).ofLp from rfl,total_mesh]

theorem known_shift (M : ℕ) :
    entropy P Set.univ (observation M (fun x => A x+B x)) (label A) ≤
      H P M B + Fintype.card K := by
  have r : (label A).refines (blank F) := by intro x; rw [blank_at]; exact Set.subset_univ _
  have b := entropy_mono P MeasurableSet.univ (observation M B) r
  have h := Shared.signal P (observation M (fun x => A x+B x)) (label A) (observation M B)
  rw [read_price]
  linarith only [b,h,sum_carry P A B M]

theorem known_noise (M : ℕ) :
    entropy P Set.univ (observation M B) (label A) ≤
      entropy P Set.univ (observation M (fun x => A x+B x)) (label A) + Fintype.card K := by
  have h := Shared.signal P (observation M B) (label A) (observation M (fun x => A x+B x))
  have b : entropy P Set.univ (observation M B)
      ((label A).pair (observation M (fun x => A x+B x))) ≤ Fintype.card K :=
    by
      apply binary_price P _ _
        (fun x b l => mesh (2^M) (A x+B x) l - mesh (2^M) (A x) l - if b l then 1 else 0)
        (fun x => flags (2^M) (A x) (B x))
      intro x y hy
      have h₁ : A y = A x := hy.1
      have h₂ : mesh (2^M) (A y+B y) = mesh (2^M) (A x+B x) := hy.2
      funext l
      rw [←h₂,←h₁,show (A y + B y).ofLp = (A y).ofLp + (B y).ofLp from rfl,total_mesh]
      ring
  linarith only [h,b]

theorem perturb (u k : ℕ) (ind : Separate P (observation (u+k) B) (label A)) :
    increment P u k B - 2*Fintype.card K ≤ increment P u k (fun x => A x+B x) := by
  let Y (l : ℕ) := observation l (fun x => A x+B x)
  have h := ind.zero
  rw [cmi,pair_unit] at h
  have b := Shared.signal P (Y (u+k)) (label A) (Y u)
  have e := entropy_mono P MeasurableSet.univ (Y (u+k)) ((label A).snd (Y u))
  rw [increment,read_price,increment_eq]
  linarith only [h,b,e,known_shift P A B u,known_noise P A B (u+k)]

theorem translated_increment (v : Space K) (u k : ℕ) :
    increment P u k B - 2*Fintype.card K ≤ increment P u k (fun x => v+B x) := by
  refine perturb P (fun _ => v) B u k ?_
  intro x
  have e : (label (fun _ : F => v)).atPoint x = Set.univ := by
    ext y
    exact iff_of_true rfl (Set.mem_univ _)
  rw [e,Set.univ_inter,probReal_univ,one_mul]

end CutOverlaps.Dictionary.Packet
