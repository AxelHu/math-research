import CutOverlaps.PhysicalParts

/-! The actual marked row law at one physical depth. The cap depends
only on the packet length, the dimension and the specified margin. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Packet
open Transfer

variable {E L K : Type*} [Fintype K] (p : Law E) (f : E → L)
    (Y : E → Space K) (θ : K → Fin 3) (t k : ℕ) (δ : ℝ)

def stripKey (z : E) := (f z,(Reference.grid θ).cell t (Y z))

def clippedRow (z : E) :=
  Kernel.sample p.mass {i | stripKey f Y θ t (p.value i) = stripKey f Y θ t z}

def gridPoint (z : E) (j : Fin (clippedRow p f Y θ t z).size) :=
  withinGrid θ t (Y (p.value ((clippedRow p f Y θ t z).value j)))

def rowError (z : E) := directionLoss (clippedRow p f Y θ t z).mass
  (gridPoint p f Y θ t z) k δ

def maxError (K : Type*) [Fintype K] (k : ℕ) (δ : ℝ) :=
  1 + Tariff.width K k + Tariff.dim K + 2*δ*k

theorem maxError_one (pos : 0 ≤ δ) : 1 ≤ maxError K k δ := by
  have w : 0 ≤ Tariff.width K k := by unfold Tariff.width; positivity
  unfold maxError
  linarith only [w,Tariff.dim_nn (K := K),
    mul_nonneg pos (Nat.cast_nonneg k)]

theorem row_same {x y : E} (h : stripKey f Y θ t y = stripKey f Y θ t x) :
    rowError p f Y θ t k δ y = rowError p f Y θ t k δ x := by
  have e : clippedRow p f Y θ t y = clippedRow p f Y θ t x := by
    unfold clippedRow
    rw [h]
  exact congrArg (fun d : Law (Fin p.size) => directionLoss d.mass
    (fun j => withinGrid θ t (Y (p.value (d.value j)))) k δ) e

theorem row_nn (z : E) : 0 ≤ rowError p f Y θ t k δ z := loss_nn _ _ _ _

theorem pieces_price {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K) :
    H P k (fun i => withinGrid θ t (X i)) ≤ Tariff.width K k + Tariff.dim K := by
  let Z i := (Natural.grid K).cell k (withinGrid θ t (X i))
  have e := subcode P Z (Tariff.code k) (Tariff.code_pos _) ((Tariff.valid_code k).2 _)
  have sum := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
    (show (fun y => bits (Tariff.code k (Z y))) ≤
      fun _ => Tariff.width K k + Tariff.dim K from fun y => by
        dsimp only
        rw [Tariff.code_length]
        exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (piece_size θ t (X y) k)))
  rw [integral_const,probReal_univ,one_smul] at sum
  exact e.trans sum

theorem row_cap (pos : 0 ≤ δ) (z : E) :
    rowError p f Y θ t k δ z ≤ maxError K k δ := by
  let d := clippedRow p f Y θ t z
  have upper : H d.mass k (gridPoint p f Y θ t z) ≤ Tariff.width K k + Tariff.dim K :=
    pieces_price θ t k d.mass (fun i => Y (p.value (d.value i)))
  refine loss_le _ _ _ _ ⟨zero_le_one.trans (maxError_one _ _ pos),?_⟩
  intro u _
  have nn : 0 ≤ H d.mass k (fun x => project u (gridPoint p f Y θ t z x)) :=
    Cells.entropy_nonneg _ MeasurableSet.univ _ _
  unfold maxError
  linarith only [upper,nn,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end CutOverlaps.Dictionary.Packet
