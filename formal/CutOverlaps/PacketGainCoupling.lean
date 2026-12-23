import CutOverlaps.PacketGainTransfer

/-! Coupling the inserted old records to an entire stationary sample.
Keep independent old past and future paths around the supplied word.
The shared word can be any statistic of the new packet. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Line Angles

variable {A : Type*} [Nonempty A] {m : ℕ}

def insertWord (z : Path A × Word A m × Path A) : Path A :=
  splice 0 (z.1,splice m (extend z.2.1,z.2.2))

theorem insert_at (z : Path A × Word A m × Path A) :
    block 0 m (insertWord z) = z.2.1 := by
  refine Eq.trans ?_ (read_extend z.2.1)
  funext i
  have lt : (i.val : ℤ) < m := by exact_mod_cast i.isLt
  simp [block,insertWord,splice,lt]

theorem inserted (x y z : Path A) (m : ℕ) :
    insertWord (x,block 0 m y,z) = splice 0 (x,splice m (y,z)) := by
  funext j
  by_cases left : j < 0
  · simp [insertWord,splice,left]
  by_cases right : j < m
  · have e : extend (block 0 m y) j = y j := by
      simpa [block, Int.toNat_of_nonneg (not_lt.mp left)] using
        congrFun (read_extend (block 0 m y)) ⟨j.toNat,by omega⟩
    simp only [insertWord,splice,if_neg left,if_pos right,e]
  simp [insertWord,splice,left,right]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν]

theorem insert_preserving (m : ℕ) :
    MeasurePreserving insertWord
      ((independent ν).prod ((marginal (bernoulli ν) m).prod (independent ν))) (independent ν) := by
  let p := independent ν
  have cut (k : ℤ) : MeasurePreserving (splice k) (p.prod p) p :=
    ⟨measurable_splice _,independent_splice ν _⟩
  have word : MeasurePreserving (block 0 m) p (marginal (bernoulli ν) m) :=
    ⟨measurable_block 0 m,rfl⟩
  have mp := (MeasurePreserving.id p).prod (word.prod (MeasurePreserving.id p))
  have meas : Measurable (insertWord (A := A) (m := m)) := by
    have h : Measurable (extend (A := A) (b := m)) := measurable_of_finite _
    exact (measurable_splice _).comp (measurable_fst.prodMk ((measurable_splice _).comp
      (((h.comp measurable_fst).prodMk measurable_snd).comp measurable_snd)))
  change MeasurePreserving _ (p.prod ((marginal (bernoulli ν) m).prod p)) p
  refine ⟨meas,?_⟩
  rw [← mp.map_eq,Measure.map_map meas mp.measurable]
  have eq : insertWord ∘ Prod.map id (Prod.map (block 0 m) id) =
      splice (A := A) 0 ∘ Prod.map id (splice m) :=
    funext fun w => inserted w.1 w.2.1 w.2.2 m
  rw [eq]
  exact ((cut 0).comp ((MeasurePreserving.id p).prod (cut m))).map_eq

end DistinctPressure.PacketGain
