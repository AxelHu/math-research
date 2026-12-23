import CutOverlaps.PlaceSelectSplitUniform
import CutOverlaps.PlaceSelectSplitNet

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

omit [Fintype A] in
theorem backward (c : Core F K) (hx : x ∈ K) (m : ℕ) :
    ∃ U : List A, U.length = m ∧ ∃ y ∈ K, run U y = x := by
  induction m generalizing x with
  | zero => exact ⟨[],rfl,x,hx,rfl⟩
  | succ m ih =>
    obtain ⟨i,z,hz,he⟩ := c.back x hx
    obtain ⟨U,hl,y,hy,eq⟩ := ih hz
    refine ⟨i::U,by rw [List.length_cons,hl],y,hy,?_⟩
    change φ i (run U y) = x
    rw [eq,he]

def margin (d : Disks.Ground F K D I V i r) := (reach d:ℝ) + d.P + 2*toll d

variable (d₀ : Disks.Ground F K D I V i r)

include d₀ in
theorem deep (n : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ U : List A, U.length = m → n ≤ loss φ I U := by
  letI : Nonempty A := ⟨i⟩
  have pow := tendsto_pow_atTop_nhds_zero_of_lt_one d₀.data.small.1.le d₀.data.small.2
  filter_upwards [pow.eventually_lt_const (period_pos n)] with m high U h
  apply le_loss d₀
  intro x hx
  have wide := d₀.data.derivative_upper U.length (MobiusOverlaps.Cuts.extend U.get)
    (d₀.base.sys.sub hx)
  rw [Shield.path_word,h] at wide
  have e := Pressure.bits_le (d₀.large _ (d₀.base.sys.sub hx)) (wide.trans high.le)
  rw [period,tolerance,Pressure.bits_two_rpow] at e
  rw [Shield.cost,bits,neg_div]
  exact le_neg.mpr e

theorem around (hx : x ∈ K) (hn : 1 ≤ n) :
    ∃ U : List A, ↑(n+reach d₀:ℕ) ≤ loss φ I U ∧ charge d₀ U ≤ n + margin d₀ ∧
      ∃ y ∈ K, run U y = x := by
  let good := fun l : ℕ => ∃ U : List A, U.length = l ∧ ↑(n+reach d₀:ℕ) ≤ loss φ I U ∧
      ∃ y ∈ K, run U y = x
  have some : ∃ l, good l := by
    obtain ⟨l,cover⟩ := (deep d₀ (n+reach d₀)).exists
    obtain ⟨U,len,eq⟩ := backward d₀.base.core hx l
    exact ⟨l,U,len,cover U len,eq⟩
  obtain ⟨U,len,low,y,hy,eq⟩ := Nat.find_spec some
  refine ⟨U,low,?_,y,hy,eq⟩
  obtain emptyU | ⟨P,j,he⟩ := List.eq_nil_or_concat U
  · rw [emptyU,empty d₀] at low
    have pos : 0 < n+reach d₀ := by omega
    exact (not_le.mpr (by exact_mod_cast pos : (0:ℝ) < ↑(n+reach d₀:ℕ)) low).elim
  rw [List.concat_eq_append] at he
  rw [he,List.length_append,List.length_singleton] at len
  have before : loss φ I P < ↑(n+reach d₀:ℕ) := by
    by_contra! le
    refine Nat.find_min some (show P.length < Nat.find some by omega)
      ⟨P,rfl,le,run [j] y,d₀.base.core.stable _ hy,?_⟩
    rwa [he,RealMultipliers.word_append] at eq
  have last := length_cost d₀ [j]
  rw [List.length_singleton,Nat.cast_one,mul_one] at last
  rw [Nat.cast_add] at before
  rw [he,charge,margin]
  linarith only [before,last,cost_upper d₀ P [j]]

end Split

end CutOverlaps.History.Sets
