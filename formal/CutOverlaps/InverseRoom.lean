import CutOverlaps.FinalTarget
import Mathlib.Topology.MetricSpace.Thickening

/-! A compact inner domain and its enlargement. Relative openness
at points of the inner domain and a one-letter inverse Lipschitz
bound give a uniform inverse neighbourhood. No estimates for long
inverse branches are part of the input. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure Extension (f : A → Action X) (Y : Type*) [MetricSpace Y] where
  incl : X → Y
  isometry : Isometry incl
  outer : A → Action Y
  agrees : ∀ a x, (outer a).map (incl x) = incl ((f a).map x)
  open_at : ∀ a x, (outer a).map (incl x) ∈ interior (range (outer a).map)
  inverse : ∀ a, ∃ C : ℝ, ∀ u v,
    dist u v ≤ C * dist ((outer a).map u) ((outer a).map v)

variable {f : A → Action X} {g : Extension f Y} {D : ℕ}

structure Room (g : Extension f Y) (D : ℕ) : Prop where
  lower : ∀ a u v, dist u v ≤ (2:ℝ)^D * dist ((g.outer a).map u) ((g.outer a).map v)
  inside : ∀ a x z, dist z ((g.outer a).map (g.incl x)) ≤ tolerance D →
    z ∈ range (g.outer a).map

theorem Extension.word (g : Extension f Y) (n : ℕ) (x : Path A) (z : X) :
    (multiply g.outer n x).map (g.incl z) = g.incl ((multiply f n x).map z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [multiply,multiply,Action.product_apply,Action.product_apply,g.agrees,ih]

theorem Room.word_lower (h : Room g D) (n : ℕ) (x : Path A) (u v : Y) :
    dist u v ≤ (2:ℝ)^(D*n) *
      dist ((multiply g.outer n x).map u) ((multiply g.outer n x).map v) := by
  induction n generalizing u v with
  | zero => simp only [Nat.mul_zero,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    refine (h.lower (x n) u v).trans ?_
    have step := mul_le_mul_of_nonneg_left
      (ih ((g.outer (x n)).map u) ((g.outer (x n)).map v)) (by positivity : (0:ℝ) ≤ 2^D)
    simpa only [multiply,Action.product_apply,Nat.mul_succ,add_comm (D*n),pow_add,mul_assoc]
      using step

theorem Room.injective (h : Room g D) (n : ℕ) (x : Path A) :
    Function.Injective (multiply g.outer n x).map := by
  intro u v eq
  have b := h.word_lower n x u v
  rw [eq,dist_self,mul_zero] at b
  exact dist_le_zero.mp b

variable [CompactSpace X]

theorem Room.internal (h : Room g D) : InverseBound f D := by
  apply action_lower
  intro a x y
  have step := h.lower a (g.incl x) (g.incl y)
  rwa [g.agrees,g.agrees,g.isometry.dist_eq,g.isometry.dist_eq] at step

theorem Extension.room [Finite A] (g : Extension f Y) : ∃ D, Room g D := by
  have all : ∀ᶠ D : ℕ in atTop, ∀ a,
      (∀ u v, dist u v ≤ (2:ℝ)^D * dist ((g.outer a).map u) ((g.outer a).map v)) ∧
      (∀ x z, dist z ((g.outer a).map (g.incl x)) ≤ tolerance D →
        z ∈ range (g.outer a).map) := by
    refine eventually_all.mpr fun a => ?_
    obtain ⟨C,bound⟩ := g.inverse a
    obtain ⟨k,hk⟩ := exists_nat_gt C
    let F : X → Y := fun x => (g.outer a).map (g.incl x)
    have compact : IsCompact (range F) :=
      isCompact_range ((g.outer a).map.continuous.comp g.isometry.continuous)
    obtain ⟨δ,hδ,near⟩ := compact.exists_cthickening_subset_open isOpen_interior
      (show range F ⊆ interior (range (g.outer a).map) from by
        rintro _ ⟨x,rfl⟩
        exact g.open_at a x)
    have lim : Tendsto (fun D : ℕ => (1/2:ℝ)^D) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [eventually_ge_atTop k,lim.eventually (gt_mem_nhds hδ)] with D hD hd
    have c : C ≤ 2^D := hk.le.trans ((Nat.cast_le.mpr hD).trans
      (by exact_mod_cast D.lt_two_pow_self.le))
    refine ⟨fun u v => (bound u v).trans (mul_le_mul_of_nonneg_right c dist_nonneg),?_⟩
    intro x z close
    rw [tolerance_nat] at close
    exact interior_subset (near (mem_cthickening_of_dist_le z (F x) δ (range F)
      (mem_range_self _) (close.trans hd.le)))
  obtain ⟨D,s⟩ := all.exists
  exact ⟨D,fun a => (s a).1,fun a => (s a).2⟩

end CutOverlaps.Components
