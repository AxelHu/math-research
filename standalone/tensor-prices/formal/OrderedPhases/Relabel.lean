module

public import OrderedPhases.Minimal

@[expose] public section

/-!
# Relabelings and redundant readouts

A column obtained by postprocessing another one imposes no additional
ordered condition. Mutual simulation preserves both integral lattices
and every depth, so it also preserves the exact shortest complete depth.
-/

namespace OrderedPhases

variable {X J K D E : Type*} (L : J → X → D) (R : K → X → E)

def Simulates : Prop := ∀ k, ∃ j, ∃ f : D → E, ∀ x, R k x = f (L j x)

variable {L R}

theorem Simulates.cancels (h : Simulates L R) {w : Word X} (hw : Cancels L w) :
    Cancels R w := by
  intro k
  obtain ⟨j,f,hf⟩ := h k
  simp_rw [hf]
  exact hw.read j (fun d => FreeGroup.of (f d))

variable [DecidableEq X]

theorem Simulates.stages (h : Simulates L R) (d : ℕ) : stage L d ≤ stage R d := by
  apply Submodule.span_mono
  rintro _ ⟨w,hw,hc,rfl⟩
  exact ⟨w,hw,h.cancels hc,rfl⟩

variable [Fintype X] [DecidableEq D] [DecidableEq E] [Fintype D]

omit [DecidableEq X] in
theorem Simulates.rels (h : Simulates L R) : relations L ≤ relations R := by
  intro z hz
  change eval (incidence L) z = 0 at hz
  change eval (incidence R) z = 0
  funext k
  obtain ⟨j,f,hf⟩ := h k
  let g (d : D) : E → ℤ := Pi.single (f d) 1
  have he := congrArg (eval g) (congrFun hz j)
  simp only [eval_apply (incidence L),Finset.sum_apply,Pi.smul_apply,map_sum,
    map_zsmul,incidence,eval_single,Pi.zero_apply,map_zero] at he
  simpa only [eval_apply,Finset.sum_apply,Pi.smul_apply,incidence,hf,g,Pi.zero_apply] using he

variable [Fintype E]

omit [Fintype D] in
theorem Simulates.lifts (h : Simulates L R) (h' : Simulates R L) (hl : Lifts L) :
    Lifts R := by
  intro z hz
  obtain ⟨w,hw,hc⟩ := hl _ (h'.rels hz)
  exact ⟨w,h.cancels hw,hc⟩

theorem Simulates.complete (h : Simulates L R) (h' : Simulates R L) (d : ℕ) :
    Complete L d ↔ Complete R d := by
  rw [Complete,Complete,le_antisymm (h.stages d) (h'.stages d),le_antisymm h.rels h'.rels]

theorem Simulates.equal_depth (h : Simulates L R) (h' : Simulates R L) :
    depth L = depth R := by
  unfold depth
  exact congrArg sInf (Set.ext (fun d => h.complete h' d))

end OrderedPhases
