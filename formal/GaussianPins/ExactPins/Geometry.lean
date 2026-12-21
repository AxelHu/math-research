import GaussianPins.ThinBanks

/-! Four thin rectangles and a centered square. All assertions before
clearing denominators hold with separation one in the digit plane. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric

variable {m r n : ℕ}

lemma ctr_lower (m : ℕ) (k : Tags) : 2*(m:ℝ)≤‖ctr m k‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  change 2*(m:ℝ)≤|((if k.1=0 then -2*(m:ℤ) else 2*m:ℤ):ℝ)|
  split <;> push_cast <;> simp

lemma bank_lower (B : Bool) (m : ℕ) (j : Labels m H) :
    (m:ℝ)-H≤‖raw B m H j‖ := by
  let v := (spin B j.1:ℂ)*rect m H j.2
  have hu : ‖v‖ ≤ (m:ℝ)+H := by simpa [v] using rect_bound m H j.2
  have hl := norm_sub_norm_le (ctr m j.1) (-v)
  rw [sub_neg_eq_add,norm_neg] at hl
  change _≤‖ctr m j.1+v‖
  linarith only [hu,hl,ctr_lower m j.1]

/-- Number of retained square digits. -/
def capacity (r : ℕ) := (2*r+1)*(2*r+1)

def core (r : ℕ) (h : n≤capacity r) (i : Fin n) := grid r (Fin.castLE h i)

lemma core_bd (h : n≤capacity r) (i : Fin n) : ‖core r h i‖≤2*(r:ℝ) :=
  grid_bound _ _

lemma core_gap (h : n≤capacity r) {i j : Fin n} (hij : i≠j) :
    1≤‖core r h i-core r h j‖ := by
  rw [←Complex.dist_eq]
  exact grid_gap r _ _ ((Fin.castLE_injective h).ne hij)

lemma mixed_gap (B : Bool) (h : n≤capacity r) (hg : H+2*r+1≤m)
    (i : Fin (count m H)) (j : Fin n) :
    1≤‖raw B m H (dec m H i)-core r h j‖ := by
  have he : (H:ℝ)+2*r+1≤m := by exact_mod_cast hg
  refine le_trans ?_ (norm_sub_norm_le _ _)
  linarith only [he,bank_lower B m (dec m H i),core_bd h j]

def layout (B : Bool) (m r : ℕ) (h : n≤capacity r) :=
  Fin.append (fun i => raw B m H (dec m H i)) (core r h)

lemma layout_gap (B : Bool) (h : n≤capacity r) (hg : H+2*r+1≤m) (hm : 2*H≤m)
    {i j : Fin (count m H+n)} (hij : i≠j) :
    1≤‖layout B m r h i-layout B m r h j‖ := by
  unfold layout
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right]
  · exact raw_gap B (by omega) hm ((dec m H).injective.ne fun e => hij (congrArg _ e))
  · exact mixed_gap B h hg _ _
  · rw [norm_sub_rev]
    exact mixed_gap B h hg _ _
  · exact core_gap h (fun e => hij (congrArg _ e))

lemma layout_bd (B : Bool) (h : n≤capacity r) (hg : H+2*r+1≤m)
    (i : Fin (count m H+n)) : ‖layout B m r h i‖≤6*(m:ℝ) := by
  unfold layout
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact raw_bound B m H _ (by omega)
  | right j =>
    rw [Fin.append_right]
    exact (core_bd h j).trans (by exact_mod_cast (show 2*r≤6*m by omega))

end ExactPins
