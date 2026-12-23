import CutOverlaps.HistorySetsMonoid
import CutOverlaps.HistorySetsPressure

/-! The #246 pressure machine applies on every sufficiently long
block. The endpoint of the limit still counts original maps and
its normalization still uses the original length. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

structure Block (F : OpenFamily Ω f) (K : Set ℂ) (m : ℕ) where
  S : System (Element F)
  positive : 0 < m
  letters : S.letters = stage F m
  scale : ∀ a, S.scale a = Sets.scale K a.val

namespace Core
variable (c : Core F K)
include c

theorem blocks : ∀ᶠ m : ℕ in atTop, Nonempty (Block F K m) := by
  filter_upwards [c.contracting,eventually_gt_atTop 0] with m high hm
  obtain ⟨r,hr,one,upper⟩ := high
  obtain ⟨d,hd,_,lower⟩ := c.lower m
  let S : System (Element F) :=
    { letters := stage F m
      nonempty := stage_nonempty F m
      scale := fun a => scale K a.val
      lo := d
      hi := r
      lo_pos := hd
      hi_lt := one
      unit_scale := c.unit
      generator_upper := fun a ha => upper _ ((mem_stage F).mp ha)
      prepend_lower := by
        intro a ha b
        obtain ⟨n,hb⟩ := b.property
        exact c.prepend ((mem_stage F).mp ha) hb (lower _ ((mem_stage F).mp ha))
      submult := by
        intro a b
        obtain ⟨m,ha⟩ := a.property
        obtain ⟨n,hb⟩ := b.property
        exact c.submult ha hb }
  exact ⟨⟨S,hm,rfl,fun _ => rfl⟩⟩

end Core

namespace Block
variable (h : Block F K m)

omit [Nonempty A] in
theorem maps (n : ℕ) : h.S.maps n = stage F (m*n) := by
  rw [DistinctPressure.Pressure.System.maps,h.letters]
  have same : (fun x y : Element F => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Element F)) := Subsingleton.elim _ _
  rw [same]
  exact stage_pow F m n

omit [Nonempty A] in
theorem sum (s : ℝ) (n : ℕ) : h.S.Z s n = Z K F s (m*n) := by
  rw [System.Z,Z,h.maps,←stage_image]
  unfold part
  rw [Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)]
  exact Finset.sum_congr rfl fun a _ => by rw [h.scale]

theorem pressure_eq (c : Core F K) (hs : 0 ≤ s) :
    h.S.pressure s = m * pressure K F s := by
  have tend : Tendsto (fun n => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h.positive) tendsto_id
  refine tendsto_nhds_unique (h.S.tendsto_pressure hs)
    ((((c.limit hs).comp tend).const_mul (m:ℝ)).congr' ?_)
  filter_upwards with n
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.positive.ne'
  rw [Function.comp_apply,h.sum,Nat.cast_mul,←mul_div_assoc,mul_div_mul_left _ _ hm]

end Block

end CutOverlaps.History.Sets
