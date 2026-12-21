import CutOverlaps.PacketLocal

/-! Conditional models of Cartesian cells factor into actual
independent samples of the individual conditional laws. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory
variable {F T L X : Type*}
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace T]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace X]

theorem local_pair {P : Measure F} [IsProbabilityMeasure P] {S : Set F}
    {R : Measure L} [IsProbabilityMeasure R] {Z : Set L}
    {Q : Measure T} [IsProbabilityMeasure Q] {U : Measure X} [IsProbabilityMeasure U]
    {f : T → F} {g : X → L} (hf : localLaw P S Q f) (hg : localLaw R Z U g) :
    localLaw (P.prod R) (S ×ˢ Z) (Q.prod U) (fun x => (f x.1,g x.2)) := by
  rintro ⟨a,b⟩
  have e : {x : T × X | (f x.1,g x.2) = (a,b)} = {t | f t = a} ×ˢ {t | g t = b} := by
    ext
    simp
  rw [e,measureReal_prod_prod,hf,hg,div_mul_div_comm,measureReal_prod_prod,
    Narrow.restricted,Narrow.restricted,Narrow.restricted,
    ←Set.singleton_prod_singleton,measureReal_prod_prod]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ Z <;> simp [ha,hb]

variable {m : ℕ} {E G : Type*} (p : Fin m → Law E) (q : Fin m → Law G)
    (D : ∀ i, Set (Fin (p i).size))

def box := Set.pi Set.univ D

theorem box_mass :
    (Narrow.copies p).real (box p D) = ∏ i, (p i).mass.real (D i) := by
  rw [box,Narrow.copies,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem box_weight (x : Samples p) :
    Narrow.weight (Narrow.copies p) (box p D) x =
      ∏ i, Narrow.weight (p i).mass (D i) (x i) := by
  rw [Narrow.restricted]
  by_cases hx : x ∈ box p D
  · rw [if_pos hx,Narrow.atom]
    refine prod_congr rfl fun i _ => ?_
    rw [Narrow.restricted,if_pos (hx i (Set.mem_univ _))]
    rfl
  obtain ⟨i,hi⟩ : ∃ i, x i ∉ D i := by
    by_contra! h
    exact hx (fun j _ => h j)
  rw [if_neg hx]
  exact (prod_eq_zero (mem_univ i) (by rw [Narrow.restricted,if_neg hi])).symm

theorem local_pi (f : ∀ i, Fin (q i).size → Fin (p i).size)
    (hf : ∀ i, localLaw (p i).mass (D i) (q i).mass (f i)) :
    localLaw (Narrow.copies p) (box p D) (Narrow.copies q) (fun x i => f i (x i)) := by
  intro x
  let A (i : Fin m) := {t | f i t = x i}
  have h : {z : Samples q | (fun i => f i (z i)) = x} = box q A := by
    ext z
    exact ⟨fun eq i _ => congrFun eq i,fun hz => funext fun i => hz i (Set.mem_univ _)⟩
  rw [h,box_mass,box_weight,box_mass,←prod_div_distrib]
  exact prod_congr rfl fun i _ => hf i (x i)

end CutOverlaps.Dictionary.Packet
