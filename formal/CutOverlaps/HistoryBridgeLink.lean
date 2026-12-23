import CutOverlaps.HistoryBridgeChart

/-! Deterministic criterion for a linked pair of genuine maps.
All smallness conditions are inequalities of real numbers. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open DistinctPressure Metric
variable {C : MarkerChart seg} {X Y : ℝ → ℝ}

theorem charts {I : Type*} [Finite I] (C : I → MarkerChart seg) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ i, Chart (C i) L := by
  choose b h using fun i => chart (C i)
  obtain ⟨V,hv⟩ := (Set.finite_range b).bddAbove
  exact ⟨max 1 V,le_max_left _ _,fun i => (h i).mono
    ((hv (mem_range_self _)).trans (le_max_right _ _))⟩

theorem link {z ε : ℝ} (hd : 0 < d) (le : d ≤ D)
    (g : Shape G R K D)
    (s : Solution F G H r R M D) (pr : 0 < r) (sub : r ≤ R)
    (c : Chart C L) (loc : MapsTo X seg seg) (loc' : MapsTo Y seg seg)
    (pos : 0 < |q|) (unit : |q| ≤ 1) (room : |q| * L ≤ r)
    (nn : 0 ≤ σ) (small : δ ≤ 1) (scale : 2*K^2*σ ≤ δ)
    (tiny : M * (|q| * L) ≤ δ) (coef : 8*L*δ ≤ z)
    (upper : M * |q|^d ≤ h)
    (approx : L * (M * L^(D+1) * |q|^D + 2*K^2*L*σ) ≤ ε) (bound : ε ≤ 1)
    (tag : Tag (C.C ∘ X) (C.C ∘ Y) δ)
    (err : Tracks F G q (C.C ∘ X) (C.C ∘ Y) σ) :
    Recovery.Link C d D z h ε X Y := by
  have hu : Input (C.C ∘ X) L := fun _ hx => c.val _ (loc hx)
  have hv : Input (C.C ∘ Y) L := fun _ hx => c.val _ (loc' hx)
  have nd : 0 ≤ δ := (by positivity : 0 ≤ 2*K^2*σ).trans scale
  have highD := hd.trans_le le
  have fit : Fits H q (C.C ∘ X) (C.C ∘ Y) δ := by
    intro t ht
    refine (pull g s hu hv room sub err nn pos ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (tag.ratio small) (by positivity :
      0 ≤ K^2*σ)).trans ?_
    rw [←mul_assoc,mul_comm (K^2*σ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right scale (abs_nonneg _)
  refine ⟨coeff H q D,(coefficients highD s pr pos unit c.big room nd tiny
    hu tag fit).trans coef,fun j hj => (high s pr pos unit hd j hj).trans upper,?_⟩
  intro t ht
  have cost := (mul_le_mul_of_nonneg_left (error highD g s pr pos hu hv room sub err nn ht)
    (zero_le_one.trans c.big)).trans approx
  exact (c.left _ (loc' ht) _ (cost.trans bound)).trans cost

end CutOverlaps.History.Scaled
