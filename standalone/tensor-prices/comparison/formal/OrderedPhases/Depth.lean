module

public import OrderedPhases.Stage

@[expose] public section

/-!
# Sharp uniform depth

When lifting holds, the least complete stage is attained by the shortest
obstruction to locality of a single phase, except in the trivial case
where every phase is local. No sharpness assumption on a chosen basis
or on a chosen list of lifted words is needed.
-/

noncomputable section

namespace OrderedPhases

variable {X J D A : Type*} [AddCommGroup A] [DecidableEq X] [Fintype X]
variable (L : J → X → D) [DecidableEq D]

/-- Use only under the lifting hypothesis, which makes the set nonempty. -/
def depth := sInf {d | Complete L d}

theorem depth_complete (h : Lifts L) : Complete L (depth L) :=
  Nat.sInf_mem (show {d | Complete L d}.Nonempty from (lifts_iff L).mp h)

theorem depth_min {d : ℕ} (h : Complete L d) : depth L ≤ d :=
  Nat.sInf_le (show d ∈ {d | Complete L d} from h)

theorem depth_le_iff (h : Lifts L) (d : ℕ) : depth L ≤ d ↔ Complete L d := by
  refine ⟨fun hd => le_antisymm (stage_le L d) ?_,depth_min L⟩
  have he : stage L (depth L) = relations L := depth_complete L h
  rw [← he]
  exact stage_mono L hd

theorem depth_zero_iff (h : Lifts L) : depth L = 0 ↔ relations L = ⊥ := by
  rw [← Nat.le_zero,depth_le_iff L h,Complete,stage_zero,eq_comm]

theorem missing_phase {d : ℕ} (hn : ¬ Complete L d) :
    ∃ q : X → UnitAddCircle, Passes L q d ∧ ¬ relations L ≤ (eval q).ker := by
  have h : ¬ relations L ≤ stage L d := fun he => hn (le_antisymm (stage_le L d) he)
  rw [lattice_le_iff] at h
  push Not at h
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,(passes_iff L q d).mpr hq,he⟩

/-- An incomplete support can fail even if one allows all depths. -/
theorem no_lift_witness [Fintype J] [Fintype D] (hn : ¬ Lifts L) :
    ∃ q : X → UnitAddCircle, ¬ Local L q ∧ ∀ d, Passes L q d := by
  obtain ⟨d,hd⟩ := stable L
  obtain ⟨q,hq,hnq⟩ := missing_phase L (d := d) (fun hh => hn ((lifts_iff L).mpr ⟨d,hh⟩))
  refine ⟨q,mt (local_iff L q).mp hnq,fun e => (passes_iff L q e).mpr ?_⟩
  have hh := (passes_iff L q d).mp hq
  rw [hd] at hh
  exact (stage_le_attainable L e).trans hh

/-- A shortest detectable word for a fixed phase. -/
def FirstFailure (q : X → A) (d : ℕ) : Prop :=
  (∀ e < d, Passes L q e) ∧
  ∃ w : Word X, w.length = d ∧ Cancels L w ∧ signed q w ≠ 0

omit [DecidableEq X] [Fintype X] [DecidableEq D] in
theorem first_iff (q : X → A) (d : ℕ) :
    FirstFailure L q d ↔ (∀ e < d, Passes L q e) ∧ ¬ Passes L q d := by
  refine and_congr_right fun h => ⟨?_,?_⟩
  · rintro ⟨w,hw,hc,he⟩ hp
    exact he (hp w hw.le hc)
  intro hn
  unfold Passes at hn
  push Not at hn
  obtain ⟨w,hw,hc,he⟩ := hn
  exact ⟨w,le_antisymm hw (le_of_not_gt fun ht => he (h _ ht w le_rfl hc)),hc,he⟩

variable [Fintype J] [Fintype D]

theorem first_failure [IsDivisibleBy A ℕ] (h : Lifts L) {q : X → A} (hn : ¬ Local L q) :
    ∃ d ≤ depth L, FirstFailure L q d := by
  classical
  have hh : ¬ Passes L q (depth L) := by
    rw [passes_iff,show stage L (depth L) = relations L from depth_complete L h,
      ← local_iff L q]
    exact hn
  have he : ∃ d, ¬ Passes L q d := ⟨depth L,hh⟩
  refine ⟨Nat.find he,Nat.find_min' he hh,(first_iff L q _).mpr ⟨?_,Nat.find_spec he⟩⟩
  exact fun _ hd => not_not.mp (Nat.find_min he hd)

theorem sharp (h : Lifts L) (hn : relations L ≠ ⊥) :
    ∃ q : X → UnitAddCircle, ¬ Local L q ∧ FirstFailure L q (depth L) := by
  have hp : 0 < depth L := Nat.pos_of_ne_zero (mt (depth_zero_iff L h).mp hn)
  have ht : ¬ Complete L (depth L - 1) := mt (depth_le_iff L h _).mpr (by omega)
  obtain ⟨q,hq,he⟩ := missing_phase L ht
  have hnl := mt (local_iff L q).mp he
  refine ⟨q,hnl,(first_iff L q _).mpr ⟨?_,?_⟩⟩
  · exact fun e hen w hw hc => hq w (hw.trans (by omega)) hc
  exact mt (((complete_iff L _).mp (depth_complete L h)) q).mp hnl

end OrderedPhases
