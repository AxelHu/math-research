import CutOverlaps.PlaceSelectMidVisual

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [Fintype X]
    [MeasurableSpace Y]
    [MeasurableSpace Γ]
    [MeasurableSpace U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ
namespace Cut
variable (f : Cut q a κ ρ γ ν) (p : Normal F K D I V i r)

variable {E : ℕ} (d : Disks.Ground F K D I V i r)

omit [Fintype A] [MeasurableSpace X] in
theorem cap (a : Target φ I M n X) :
    (Fintype.card X:ℝ) ≤ (2:ℝ)^(M*n) := by
  rw [pow_mul]
  exact_mod_cast a.card.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem width (short : ∀ z, a.length+(f.short z).length ≤ E*n)
    (x : X) (z : Y) :
    period ((d.P*E)*n) ≤ Locate.attr φ (Locate.join a.word (f.short z) x) := by
  refine le_trans ?_ (d.slope _ (d.base.sys.sub d.origin)).1
  apply Jet.anti
  rw [Locate.join,List.length_append,a.len,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (short z)

omit [Fintype A] in
theorem near (live : 1 ≤ M) {w₀ x y : Path q.R}
    (hx : x ∈ (symbol (a.tag u ∘ f.target)).atPoint w₀)
    (hy : y ∈ (symbol (a.tag u ∘ f.target)).atPoint w₀) :
    ∀ z ∈ I, dist (run (a.word (f.truePick x)) z)
      (run (a.word (f.truePick y)) z) ≤ (1:ℕ)*period u := by
  have one : a.tag u (f.truePick x) = a.tag u (f.truePick w₀) := hx
  have two : a.tag u (f.truePick y) = a.tag u (f.truePick w₀) := hy
  intro z hz
  simpa only [Nat.cast_one,one_mul] using a.near live (one.trans two.symm) _ hz

variable [Fintype Y] [Fintype Γ] [Fintype U]
variable [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    [MeasurableSingletonClass Y] [Nonempty X]
    {c : Locate.Atlas I V} {t s : ℝ}

theorem locate (pay : Locate.Budget d c C n (M*n) ((d.P*E)*n) v o T N)
    (gaps : Locate.Gaps n s t w) (lim : ⌈t⌉₊ ≤ J*n)
    (small : ∀ z, Locate.attr φ (f.short z) ≤ period (v+(J+1)*n))
    (power : Locate.Power ρ (fun z => run (f.short z) 0) v (period ((3*M+J+1)*n))) :
    ∃ bad : Set (Path q.R), MeasurableSet bad ∧
      q.paths.real bad ≤ 1/(Fintype.card X:ℝ) ∧
      ∀ w ∉ bad, ∀ C, 2 ≤ C → ∀ i j, Locate.Pair φ I
        (a.word i) (a.word j) (f.short (f.shown (w 0))) (depth t) C
        (period ((d.P*E)*n)*mesh X (depth t)) (period (depth s+M*n+1)) := by
  obtain ⟨bad,size,good⟩ := pay.sample gaps (p₀ := M) rfl (cap a) lim
    a.word f.short small power
  have mb := (Set.toFinite bad).measurableSet
  exact ⟨_,f.shown_map.measurable mb,
    (f.shown_map.measureReal_preimage mb.nullMeasurableSet).le.trans size,
    fun x hx => good _ hx⟩

end Cut
end Mid

end CutOverlaps.History.Sets
