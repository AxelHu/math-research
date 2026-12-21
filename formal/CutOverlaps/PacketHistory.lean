import CutOverlaps.PacketFamily

/-! Conditioning a true current-plus-old sum on the current cell and
all the fine old labels. The resulting independent model has a
known translation, including the exact original packet offset. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells Transfer
variable {E L K F : Type*} [Fintype K] {m : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)

def history (u : ℕ) : Cells (F × Samples p) :=
  label (fun z => (mesh (2^u) (X z.1),fun i => f i ((p i).value (z.2 i))))

omit [Fintype K] in
theorem history_eq (u : ℕ) (z : F × Samples p) :
    (history X p f u).atPoint z = (observation u X).atPoint z.1 ×ˢ cells p f z.2 := by
  ext w
  change ((mesh (2^u) (X w.1),fun i => f i ((p i).value (w.2 i))) =
    (mesh (2^u) (X z.1),fun i => f i ((p i).value (z.2 i)))) ↔ _
  rw [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1,fun i _ => congrFun h.2 i⟩,
    fun h => ⟨h.1,funext fun i => h.2 i (Set.mem_univ _)⟩⟩

omit [Fintype K] [IsProbabilityMeasure P] in
theorem current_live {u : ℕ} {z : F × Samples p}
    (live : 0 < (P.prod (Narrow.copies p)).real ((history X p f u).atPoint z)) :
    0 < P.real ((observation u X).atPoint z.1) := by
  rw [history_eq,measureReal_prod_prod] at live
  exact pos_of_mul_pos_left live measureReal_nonneg

def lift (t u : ℕ) (z : F × Samples p)
    (w : Fin (current P X u z.1).size × Samples (blocks p f Y (t+u) z.2)) :
    F × Samples p :=
  ((current P X u z.1).value w.1,positions p f Y (t+u) z.2 w.2)

theorem conditional (t u : ℕ) (z : F × Samples p)
    (live : 0 < (P.prod (Narrow.copies p)).real ((history X p f u).atPoint z)) :
    localLaw (P.prod (Narrow.copies p)) ((history X p f u).atPoint z)
      ((current P X u z.1).mass.prod (Narrow.copies (blocks p f Y (t+u) z.2)))
      (lift P X p f Y t u z) := by
  rw [history_eq]
  exact local_pair (sample_law P _ (current_live P X p f live))
    (blocks_live p f Y (t+u) z.2)

def combined (t : ℕ) (z : F × Samples p) := X z.1 + (2:ℝ)^t • old p Y z.2

theorem decomposition (t u : ℕ) (z : F × Samples p)
    (w : Fin (current P X u z.1).size × Samples (blocks p f Y (t+u) z.2)) :
    (2:ℝ)^u • combined X p Y t (lift P X p f Y t u z w) =
      (lattice (mesh (2^u) (X z.1)) + drift p f Y (t+u) z.2) +
        noisy (currentCell P X u z.1) (blocks p f Y (t+u) z.2) w := by
  simp only [combined,lift,smul_add,smul_smul,mul_comm ((2:ℝ)^u) ((2:ℝ)^t),
    ←pow_add,blocks_value,noisy,currentCell]
  abel

end CutOverlaps.Dictionary.Packet
