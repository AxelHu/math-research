import MultiplicativeConvolutions.ActualSpareConditionalConvolution

/-! Replacing the original IID letters by consecutive fixed-length
blocks is exactly a measurable reindexing of the original process.
The block sequence has the IID product of the original letter masses. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalBlockAlphabet
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.BernoulliPrefixLaw

def blockIndex (h : ℕ) (hh : 0<h) : (ℕ×Fin h)≃ℕ :=
  Equiv.ofBijective (fun p=>p.1*h+p.2.1) (by
    constructor
    · intro x y hxy
      change x.1*h+x.2.1=y.1*h+y.2.1 at hxy
      have hx := x.2.2
      have hy := y.2.2
      have he₁ : x.1=y.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · have H := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at H
          omega
        · have H := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at H
          omega
      have he₂ : x.2.1=y.2.1 := by rw [he₁] at hxy; omega
      exact Prod.ext he₁ (Fin.ext he₂)
    · intro n
      refine ⟨(n/h,⟨n%h,Nat.mod_lt _ hh⟩),?_⟩
      simpa only [Nat.mul_comm] using Nat.div_add_mod n h)

def originalBlocks {m h : ℕ} (x : ℕ→Fin m) (i : ℕ) (j : Fin h) := x (i*h+j.1)

theorem measurable_originalBlocks {m h : ℕ} :
    Measurable (originalBlocks : (ℕ→Fin m)→ℕ→Fin h→Fin m) :=
  measurable_pi_lambda _ (fun _=>measurable_pi_lambda _ (fun _=>measurable_pi_apply _))

theorem originalBlocks_law {m h : ℕ} (hh : 0<h) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    (law μ).map (originalBlocks (h:=h)) =
      Measure.infinitePi (fun _ : ℕ=>Measure.pi (fun _ : Fin h=>μ)) := by
  let e := (blockIndex h hh).symm
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : ℕ×Fin h=>Fin m) e
  let cur := MeasurableEquiv.curry ℕ (Fin h) (Fin m)
  have hE : originalBlocks (h:=h) = cur ∘ reindex := by
    funext x i j
    dsimp [cur,reindex,e]
    change x (i*h+j.1) = (MeasurableEquiv.piCongrLeft (fun _ : ℕ×Fin h=>Fin m)
      (blockIndex h hh).symm) x (i,j)
    simp only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,Equiv.symm_symm,cast_eq]
    rfl
  rw [hE,←Measure.map_map cur.measurable reindex.measurable]
  have HR : (law μ).map reindex=Measure.infinitePi (fun _ : ℕ×Fin h=>μ) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ×Fin h=>μ) e
  rw [HR]
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.infinitePi_map_curry (fun _ : ℕ=>fun _ : Fin h=>μ))

theorem equal_probability_reversal {m h : ℕ} (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (w : Fin h→Fin m) (σ : Equiv.Perm (Fin h)) :
    (Measure.pi (fun _ : Fin h=>μ)) {w ∘ σ}=(Measure.pi (fun _ : Fin h=>μ)) {w} := by
  rw [Measure.pi_singleton,Measure.pi_singleton]
  exact Equiv.prod_comp σ (fun j=>μ {w j})

end MultiplicativeConvolutions.OriginalBlockAlphabet
