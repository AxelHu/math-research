import LatticeRead.Transfer

/-! # A scalar clock lifted back to square frames -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Arithmetic

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}

def step (p : Measure L) (A : L → InvertibleMatrix (Fin r)) (i : L) :=
  log |(A i).val.det| - log (p.real {i})

structure Arithmetic (p : Measure L) (A : L → InvertibleMatrix (Fin r))
    (m : L → ℤ) (h : ℝ) : Prop where
  pos : ∀ i, 0 < p.real {i}
  span : 0 < h
  centre : ∑ i, p.real {i} * step p A i = 0
  grid : ∀ i, step p A i = m i * h
  maximal : AddSubgroup.closure (range m) = ⊤

namespace Arithmetic
variable (H : Arithmetic p A m h)
include H

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
lemma oscillates : ∃ i, m i ≠ 0 := by
  by_contra! hn
  have hc : AddSubgroup.closure (range m) ≤ (⊥ : AddSubgroup ℤ) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact AddSubgroup.mem_bot.mpr (hn i)
  rw [H.maximal] at hc
  have hb : (1 : ℤ) ∈ (⊥ : AddSubgroup ℤ) := hc (AddSubgroup.mem_top _)
  exact one_ne_zero (AddSubgroup.mem_bot.mp hb)

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
lemma active : ∃ i, step p A i ≠ 0 := by
  obtain ⟨i,hi⟩ := H.oscillates
  exact ⟨i,by rw [H.grid]; exact mul_ne_zero (Int.cast_ne_zero.mpr hi) H.span.ne'⟩

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
lemma critical : CriticalModel p A r :=
  Or.inr ⟨(Fintype.card_fin r).symm,H.centre,H.active⟩

lemma walk : Walk (fun i ↦ p.real {i}) m := by
  have he := H.centre
  simp_rw [H.grid,← mul_assoc,← Finset.sum_mul] at he
  have hm := (mul_eq_zero.mp he).resolve_right H.span.ne'
  obtain ⟨i,hi⟩ := H.oscillates
  refine ⟨H.pos,Interaction.letter_total p,hm,?_,?_,H.maximal⟩
  · by_contra! h
    have hn := lt_of_le_of_ne (h i) hi
    exact (Finset.sum_neg' (s := Finset.univ) (f := fun j ↦ p.real {j} * (m j:ℝ))
      (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (H.pos _).le (by exact_mod_cast h j))
      ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (H.pos _) (by exact_mod_cast hn)⟩).ne hm
  by_contra! h
  have hp := lt_of_le_of_ne (h i) (Ne.symm hi)
  exact (Finset.sum_pos' (s := Finset.univ) (f := fun j ↦ p.real {j} * (m j:ℝ))
    (fun j _ ↦ mul_nonneg (H.pos _).le (by exact_mod_cast h j))
    ⟨i,Finset.mem_univ _,mul_pos (H.pos _) (by exact_mod_cast hp)⟩).ne' hm

end Arithmetic

end Arithmetic

section Flat

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}

def oneState (p : Measure L) [IsProbabilityMeasure p] :=
  directions p (fun (_ : Unit) _ ↦ ())

def flat (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix (Fin r)) :=
  (oneState p).lift (fun _ ↦ step p A)

theorem clock (H : Arithmetic p A m h) :
    Nonempty (Clock (flat p A) Prod.snd) := by
  let δ := step p A
  let P := oneState p
  let g := fun (_ : Unit) ↦ δ
  let ψ := fun (_ : Unit) ↦ (0:ℝ)
  have eq (s : Unit) (i : L) : P.increment g ψ s i = δ i := by
    simp [Chain.increment,g,ψ]
  have hj : 0 ≤ Row.jump δ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have w := P.lift_walk g ψ (le_refl 0) hj (fun _ ↦ le_of_eq (abs_zero)) (by
    intro s
    simp only [eq]
    exact H.centre) (by
    intro s i
    rw [eq]
    exact Finset.single_le_sum (f := fun j ↦ |δ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hv := Row.spread_pos (δ := δ) H.pos H.active
  refine ⟨⟨_,_,_,1,_,w,?_,hv⟩⟩
  intro s
  change Row.spread _ δ ≤ (P.lift g).atTime
    (fun t ↦ (Chain.raised ψ t - Chain.raised ψ s)^2) 1 s
  simp only [Chain.atTime,Chain.step,P.jump_eq,eq]
  exact le_rfl

def forget (s : Frame (Fin r) r × ℝ) := ((),s.2)

lemma commutes (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix (Fin r))
    (s : Frame (Fin r) r × ℝ) (i : L) :
    forget ((levels p A r).move s i) = (flat p A).move (forget s) i := by
  change ((),s.2 + rise p A s.1 i) = ((),s.2 + step p A i)
  rw [rise,square_frame (Fintype.card_fin _).symm,step]

end Flat

section Rename

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}
    {D : Clock (flat p A) Prod.snd} {d : Clock (levels p A r) Prod.snd}
    {σ : ℕ → Unit × ℝ → Measure (ℕ → L)}
    (R : ∀ n : ℕ, Law (flat p A) Prod.snd D.M D.D (n:ℝ) (σ n))

lemma transfer_V (D : Clock (flat p A) Prod.snd) (d : Clock (levels p A r) Prod.snd)
    (n : ℝ) (s : Frame (Fin r) r × ℝ) :
    V (flat p A) Prod.snd D.M D.D n (forget s) = V (levels p A r) Prod.snd d.M d.D n s := by
  have H := BranchLaw.solution D.walk n
  refine congrFun (BranchLaw.canonical
    (f := fun u ↦ V (flat p A) Prod.snd D.M D.D n (forget u))
    (fades d.walk d.variance d.pos n) ?_ (BranchLaw.solution d.walk n)) s
  refine ⟨fun u hu ↦ H.dead _ hu,?_,?_⟩
  · intro u hu
    rw [H.mean (forget u) hu,Chain.step,Chain.step]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [commutes]; rfl
  obtain ⟨C,hC⟩ := H.error
  exact ⟨C,fun u hu ↦ hC (forget u) hu⟩

def replay (σ : ℕ → Unit × ℝ → Measure (ℕ → L)) (n : ℕ)
    (s : Frame (Fin r) r × ℝ) := σ n (forget s)

include R in
theorem inherit_laws (d : Clock (levels p A r) Prod.snd) (n : ℕ) :
    Law (levels p A r) Prod.snd d.M d.D (n:ℝ) (replay σ n) := by
  refine ⟨fun s ↦ (R n).finite (forget s),
    fun s ↦ ((R n).mass (forget s)).trans (transfer_V D d _ s),
    fun s ↦ (R n).stays (forget s),?_⟩
  intro s hs E hE
  rw [replay,(R n).push (forget s) hs E hE]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [replay,commutes]
  rfl

end Rename

end LatticeRead
end
