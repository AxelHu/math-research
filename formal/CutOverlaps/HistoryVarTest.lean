import CutOverlaps.HistoryVarColor

/-! Simultaneous finite messages for all tests used by the
arithmetic tree. Combining two messages multiplies their sizes. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

variable {G H : Set Index}

def Controls (G : Set Index) (k : ℕ) (P : ℂ → Prop) : Prop :=
  ∀ x ∈ G, ∃ tag : List A → Color (r.n x.2) k,
    ∀ w ∈ r.W x.2, ∀ u ∈ r.W x.2, tag w = tag u →
      r.clash q G x w u → P (r.gap q x w u)

def Test (P : ℂ → Prop) := ∃ G ∈ late, ∃ k, r.Controls q G k P

variable {r q}

theorem Test.both {P Q R : ℂ → Prop} (a : r.Test q P) (b : r.Test q Q)
    (f : ∀ z, P z → Q z → R z) : r.Test q R := by
  obtain ⟨G,g,i,s⟩ := a
  obtain ⟨H,h,j,t⟩ := b
  refine ⟨G ∩ H,inter_mem g h,i+j,?_⟩
  intro x hx
  obtain ⟨u,l⟩ := s x hx.1
  obtain ⟨v,m⟩ := t x hx.2
  let e : Color (r.n x.2) i × Color (r.n x.2) j ≃ Color (r.n x.2) (i+j) :=
    finProdFinEquiv.trans (finCongr (pow_add _ _ _).symm)
  refine ⟨fun w => e (u w,v w),?_⟩
  intro w hw z hz same hit
  have pair := e.injective same
  exact f _ (l _ hw _ hz (congrArg Prod.fst pair) (hit.mono inter_subset_left))
    (m _ hw _ hz (congrArg Prod.snd pair) (hit.mono inter_subset_right))

variable (r q)

theorem active_test {B : ℝ} (active : ∃ a, v (q.a a) ≠ 1) (positive : 0 < B) :
    r.Test q (fun x => v x ≤ B) := by
  obtain ⟨G,h,ok⟩ := r.active q v active positive
  exact ⟨G,h,0,fun x hx => ⟨fun _ => ⟨0,by simp⟩,fun w hw z hz _ => ok x hx w hw z hz⟩⟩

end Schedule

end CutOverlaps.History.Sets.Variation
