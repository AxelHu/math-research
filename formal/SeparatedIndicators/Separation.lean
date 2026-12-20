import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The finite support alternative. If every nonnegative direction is
bounded by a member of a finite family, a single convex combination
dominates all coordinates at once.
-/

noncomputable section
namespace SeparatedIndicators
open Finset Set

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {c : ι → ℝ} {g : α → ι → ℝ}

def supported (c : ι → ℝ) (g : α → ι → ℝ) :=
  ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∃ a, ∑ i, v i*c i ≤ ∑ i, v i*g a i

theorem hull_domination (hs : supported c g) :
    ∃ y ∈ convexHull ℝ (Set.range g), c ≤ y := by
  classical
  by_contra! hn
  have hd : Disjoint (convexHull ℝ (Set.range g)) (Ici c) :=
    disjoint_left.mpr fun y hy hcy => hn y hy hcy
  obtain ⟨f,a,b,hf,hab,hg⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) ((finite_range g).isCompact_convexHull ℝ)
    (convex_Ici c) isClosed_Ici hd
  let e := fun i j : ι => if i=j then (1:ℝ) else 0
  let v := fun i => f (e i)
  have hb : b < f c := hg _ self_mem_Ici
  have hv (i : ι) : 0 ≤ v i := by
    by_contra! he
    let t := (f c-b)/(-v i)
    have ht : 0 < t := div_pos (sub_pos.mpr hb) (neg_pos.mpr he)
    have hh : c + t • e i ∈ Ici c := by
      intro j
      change c j ≤ c j + t*(if i=j then (1:ℝ) else 0)
      split <;> simp [ht.le]
    have ht' : t*v i = b-f c := by
      unfold t
      rw [div_neg,neg_mul,div_mul_cancel₀ _ he.ne,neg_sub]
    have hl := hg _ hh
    rw [map_add,map_smul,smul_eq_mul] at hl
    change b < f c + t*v i at hl
    linarith only [hl,ht']
  have hx (x : ι → ℝ) : ∑ i, v i*x i = f x := by
    have he : ∑ i, x i • e i = x := by
      ext j
      simp [Finset.sum_apply,e]
    conv_rhs => rw [← he]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  obtain ⟨j,hj⟩ := hs v hv
  rw [hx,hx] at hj
  exact hj.not_gt ((hf _ (subset_convexHull ℝ _ (mem_range_self j))).trans (hab.trans hb))

theorem mixture_domination (hs : supported c g) :
    ∃ (δ : Type) (_ : Fintype δ) (π : δ → ℝ) (a : δ → α),
      (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ ∀ i, c i ≤ ∑ j, π j*g (a j) i := by
  obtain ⟨y,hy,hc⟩ := hull_domination hs
  obtain ⟨δ,inst,π,z,hπ,hp,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose a ha using hz
  refine ⟨δ,inst,π,a,hπ,hp,fun i => (hc i).trans_eq ?_⟩
  rw [← he,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [ha,Pi.smul_apply,smul_eq_mul]

end SeparatedIndicators
