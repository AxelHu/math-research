import MultiplicativeConvolutions.AffineInterceptGrid
import MultiplicativeConvolutions.ReportListComparison

/-! Given the revealed labels, a translation may still depend on a
bounded alphabet of spare bits. Reading the bits plus a bounded grid
ambiguity suffices for the unshifted true entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteTranslatedGridCost
open Set Finset
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical
variable {I W T : Type*} [Fintype I] [Fintype W] [Fintype T]

theorem translated_grid_cost (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (X Y : W→I→ℝ) (bits : W→T) (shift : T→I→ℝ) (r : ℝ) (hr : 0<r)
    (h : ∀ w,p w≠0→∀ i,X w i=Y w i+shift (bits w) i) :
    H p (fun w=>shiftedIndex r 0 (X w))≤H p (fun w=>shiftedIndex r 0 (Y w))+
      Real.log (Fintype.card T)+Real.log (5^(Fintype.card I):ℕ) := by
  let f (w : W) := shiftedIndex r 0 (Y w)
  let u (b : T) (i : I) := r*shift b i
  let G (w : W) := shiftedIndex r (u (bits w)) (Y w)
  have he := H_eq_on_support p (fun w=>shiftedIndex r 0 (X w)) G (fun w hw=>by
    funext i;change ⌊r*X w i+0⌋=⌊r*Y w i+r*shift (bits w) i⌋;rw [h w hw i,mul_add,add_zero])
  rw [he]
  choose L hK hL using fun b:T=>coarse_list_given_fine_index hr.le hr le_rfl (u b) (0:I→ℝ) (range Y)
  have hh := H_le_of_list p hp h1 (fun w=>(bits w,f w)) G (fun z=>L z.1 z.2)
    (fun w=>hL (bits w) (Y w) ⟨w,rfl⟩) _ (fun z=>hK z.1 z.2)
  exact hh.trans (add_le_add_left (H_pair_extra p hp h1 f bits).2 _)

end MultiplicativeConvolutions.FiniteTranslatedGridCost
