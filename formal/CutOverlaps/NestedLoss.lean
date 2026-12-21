import CutOverlaps.GridLoss

/-! Removing the coarse normalization from the inner current cell.
The independent-history law and the single marked-row model are
compared by equality of means of arbitrary scalar tests. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Packet
open Transfer

variable {E L K : Type*} [Fintype K] (p : Law E) (f : E → L)
    (Y : E → Space K) (θ : K → Fin 3) (t k : ℕ) (δ : ℝ)

variable (i : Fin p.size)

def retained := partLaw p (stripKey f Y θ t) i

def remainderAt (x : Fin (retained p f Y θ t i).size) :=
  withinGrid θ t (Y ((retained p f Y θ t i).value x))

variable (h : ℕ)

theorem finer_row (x : Fin (retained p f Y θ t i).size) :
    (observation h (remainderAt p f Y θ t i)).atPoint x =
      row (retained p f Y θ t i) (stripKey f Y θ (t+h)) x := by
  let d := retained p f Y θ t i
  ext y
  have same : stripKey f Y θ t (d.value y) = stripKey f Y θ t (d.value x) :=
    (part_known p _ i y).trans (part_known p _ i x).symm
  change mesh (2^h) (withinGrid θ t (Y (d.value y))) =
      mesh (2^h) (withinGrid θ t (Y (d.value x))) ↔
    stripKey f Y θ (t+h) (d.value y) = stripKey f Y θ (t+h) (d.value x)
  rw [piece_same _ _ _ _ _ (Prod.mk.inj same).2,stripKey,stripKey,(Prod.mk.inj same).1]
  exact ⟨congrArg (Prod.mk _),fun e => (Prod.mk.inj e).2⟩

theorem nested_mean (x : Fin (retained p f Y θ t i).size) (g : Space K → ℝ) :
    let d := retained p f Y θ t i
    let X := remainderAt p f Y θ t i
    (∫ u, g (currentCell d.mass X h x u) ∂(current d.mass X h x).mass) =
      Cell.average p (stripKey f Y θ (t+h))
        (fun z => g (withinGrid θ (t+h) (Y z))) (d.value x) := by
  let d := retained p f Y θ t i
  let X := remainderAt p f Y θ t i
  let G := stripKey f Y θ (t+h)
  have e : (observation h X).atPoint x = row d G x := finer_row p f Y θ t i h x
  have live : 0 < d.mass.real ((observation h X).atPoint x) := e ▸ row_live d G x
  let c := current d.mass X h x
  let F z := g (withinGrid θ (t+h) (Y z))
  have obs (u : Fin c.size) : g (currentCell d.mass X h x u) = F (d.value (c.value u)) := by
    have b : mesh (2^h) (X (c.value u)) = mesh (2^h) (X x) :=
      Kernel.supported _ _ live u
    rw [currentCell,←b]
    exact congrArg g (piece_split θ t (Y (d.value (c.value u))) h)
  have fin : related G (stripKey f Y θ t) :=
    nested f Y θ (Nat.le_add_right _ _)
  have inS : stripKey f Y θ t (d.value x) = stripKey f Y θ t (p.value i) :=
    part_known p _ i x
  change (∫ u, g (currentCell d.mass X h x u) ∂c.mass) = Cell.average p G F (d.value x)
  simp_rw [obs]
  rw [←restrict_average p (stripKey f Y θ t) i fin inS F]
  have ec : c = rowLaw d G x := congrArg (Kernel.sample d.mass) e
  rw [ec]
  exact part_integral d G x F

theorem nested_loss (x : Fin (retained p f Y θ t i).size) :
    let d := retained p f Y θ t i
    cellLoss d.mass (remainderAt p f Y θ t i) k δ h x =
      rowError p f Y θ (t+h) k δ (d.value x) := by
  let d := retained p f Y θ t i
  change directionLoss _ _ _ _ = directionLoss _ _ _ _
  apply loss_by_mean
  intro g
  exact (nested_mean p f Y θ t i h x g).trans
    (part_integral p (stripKey f Y θ (t+h)) ((rowLaw p (stripKey f Y θ t) i).value x)
      (fun z => g (withinGrid θ (t+h) (Y z)))).symm

end CutOverlaps.Dictionary.Packet
