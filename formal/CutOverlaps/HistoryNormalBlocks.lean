import CutOverlaps.HistorySetsGap

/-! Passing to the physical alphabet of long words preserves the
attractor. The pressure still counts distinct transformations. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

open TestGeometry (product)
variable {D : ℝ} {I U V : Set ℂ} {q : ℂ}


theorem blocked_letters (F : OpenFamily Ω f) (pos : 0 < n) :
    letters (blocked_family F pos) = level F n := by
  ext a
  rw [letters, Finset.mem_image, mem_level]
  constructor
  · rintro ⟨u,_,rfl⟩
    refine ⟨List.ofFn u,List.length_ofFn ..,act_ext.mp ?_⟩
    intro z hz
    rw [read_word F _ hz,←product_word,at_point _ hz]
    rfl
  rintro ⟨w,len,rfl⟩
  obtain ⟨u,eq⟩ := one_block f len
  refine ⟨u,Finset.mem_univ _,(act_ext.mp ?_).symm⟩
  intro z hz
  rw [read_word F _ hz,←eq,at_point _ hz]
  rfl

theorem blocked_level (F : OpenFamily Ω f) (pos : 0 < n) (m : ℕ) :
    level (blocked_family F pos) m = level F (n*m) := by
  rw [level,blocked_letters F pos,level,level,pow_mul]

namespace Core

theorem blocked (c : Core F K) (pos : 0 < n) : Core (blocked_family F pos) K where
  compact := c.compact
  live := c.live
  sub := c.sub
  forward u := by rw [product_word]; exact c.stable _
  back z hz := by
    obtain ⟨a,ha,y,hy,rfl⟩ := c.preimage n hz
    rw [←blocked_letters F pos,letters,Finset.mem_image] at ha
    obtain ⟨u,_,rfl⟩ := ha
    refine ⟨u,y,hy,?_⟩
    rw [at_point _ (c.sub hy)]
    rfl

theorem blocked_pressure (c : Core F K) (pos : 0 < n) (hs : 0 ≤ s) :
    pressure K (blocked_family F pos) s = n * pressure K F s := by
  have tend : Tendsto (fun m => n*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m pos) tendsto_id
  refine tendsto_nhds_unique ((c.blocked pos).limit hs)
    ((((c.limit hs).comp tend).const_mul (n:ℝ)).congr' ?_)
  filter_upwards with m
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [Function.comp_apply,Z,Z,blocked_level F pos,Nat.cast_mul,←mul_div_assoc,mul_div_mul_left _ _ hn]

theorem blocked_gap (c : Core F K) (pos : 0 < n) (gap : Gap F K D) :
    Gap (blocked_family F pos) K D := by
  refine ⟨gap.1,gap.2.1,?_⟩
  rw [c.blocked_pressure pos ENNReal.toReal_nonneg]
  exact mul_pos (by exact_mod_cast pos) gap.2.2

end Core

end CutOverlaps.History.Sets
