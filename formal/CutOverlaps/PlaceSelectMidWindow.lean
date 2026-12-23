import CutOverlaps.PlaceSelectMidWidths

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ
namespace Cut
variable (f : Cut q a κ ρ γ ν) (p : Normal F K D I V i r)

variable [Nonempty X] {E : ℕ} {c : Locate.Atlas I V} {s t : ℝ}
    (d : Disks.Ground F K D I V i r) {label : Cells Γ} {O : Cells (Path q.R)}

theorem window (live : 1 ≤ M)
    (pay : Locate.Budget d c C n (M*n) ((d.P*E)*n) v o T N)
    (gaps : Locate.Gaps n s t w) (lim : ⌈t⌉₊ ≤ J*n)
    (short : ∀ z, a.length+(f.short z).length ≤ E*n)
    (early : n+((d.P*E)*n)+(T+N) ≤ u)
    (small : ∀ z, Locate.attr φ (f.short z) ≤ period (v+(J+1)*n))
    (power : Locate.Power ρ (fun z => run (f.short z) 0) v (period ((3*M+J+1)*n)))
    (cost : ∀ z, ∀ a ∈ I, ∀ b ∈ I, dist a b ≤ (2:ℝ)^o *
      dist (run (f.front z) a) (run (f.front z) b))
    (a₀ : Lens.Precision D ε θ) (high : 2*d.data.maximum ≤ C)
    (gate : Lens.Gate φ I label N T C) (actual : gate.word = f.door)
    (budget : Lens.Budget d a₀ C 4 N T B (Fintype.card X))
    (lists : Lens.Tails (ν.prod (q.seedLaw d.base)) f.seed N B a₀.β)
    (rich : ∀ y : U × K, (D-a₀.η)*N ≤ Cells.entropy γ univ
      (Lens.polar D N (gate.read f.seed y)) label)
    (showing : O.refines (symbol f.shown)) (read : O.refines (symbol f.gate))
    (loc : O.refines (q.location d.base w)) :
    (1-ε)*Cells.entropy q.paths univ (symbol (a.tag (depth s) ∘ f.target))
      (symbol (a.tag u ∘ f.target)) ≤
      cmi q.paths (symbol f.target) O (symbol (a.tag u ∘ f.target)) + 6 := by
  obtain ⟨bad,marked,rare,correct⟩ := f.locate d pay gaps lim small power
  have pc : 0 < C := by linarith only [d.data.large,high]
  have two : 2 ≤ C := by linarith only [d.data.large,high]
  let fresh := f.fresh d.base
  refine Lens.observe d a₀ gate budget pc (f.seed_mem d.base) (f.measurable d.base)
    rich fresh (by norm_num) lists f.known f.base_read f.decides showing marked rare ?_
  intro R cell
  by_cases h : R ⊆ bad
  · exact Or.inl h
  obtain ⟨x,hx,ok⟩ := Set.not_subset.mp h
  let S := (symbol (a.tag u ∘ f.target)).pair (symbol f.shown)
  rw [← S.eq_of_mem cell hx]
  let σ := Lens.prepare d a₀ gate budget pc (f.seed_mem d.base) (f.measurable d.base) rich fresh
  have ready := pay.ready gaps high (cap a) a.word (f.short (f.shown (x 0)))
    (S := f.truePick '' S.atPoint x)
    (mem_image_of_mem f.truePick (S.mem x)) pay.fixed.large early
    (fun y _ => f.width d short y _)
    (by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact f.near live ha.1 hb.1)
    (correct x ok C two)
  have order : T+N ≤ depth t := by
    have a := Locate.Budget.stop gaps
    have b := pay.cap
    omega
  exact Or.inr ⟨ready.site (g := gate) (s := σ) le_rfl order
    (fun _ _ _ _ => f.resolved live)
    (f.seen d.base (σ := σ) gate actual rfl read loc cost x)⟩

end Cut
end Mid

end CutOverlaps.History.Sets
