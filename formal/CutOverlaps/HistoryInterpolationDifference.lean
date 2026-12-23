import CutOverlaps.HistoryInterpolationSample

/-! A bound on any chosen derivative of a difference of two
arbitrary word maps. Neither prefix length appears in the bound. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {d n m : ℕ} {x y r K M H : ℝ} {f g h : ℝ → ℝ}

theorem unit_derivative {U : Piece G} (e : Extends U.act f)
    (hx : x ∈ seg) : |deriv f x| ≤ 1 :=
  (Extends.deriv_le (g := U.value.val) e ⟨x,hx⟩).trans
    (G.family.system.scale_le_one U.value.property)

theorem differences (G : Generators σ) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U V : Piece G, ∃ f : ℝ → ℝ,
      EqOn (fun t => line U t-line V t) f seg ∧ AnalyticOnNhd ℝ f seg ∧
      ∀ t ∈ seg, |iteratedDeriv (n+2) f t| ≤ M := by
  obtain ⟨M,big,all⟩ := Jet.normalized G hol (n+2)
  have p := zero_le_one.trans big
  refine ⟨M+M,by positivity,?_⟩
  intro U V
  obtain ⟨u,hu,au,bu⟩ := all U.value.property
  obtain ⟨v,hv,av,bv⟩ := all V.value.property
  refine ⟨fun t => u t-v t,?_,fun t ht => (au _ ht).sub (av _ ht),?_⟩
  · exact fun _ ht => congrArg₂ (·-·) (agrees (U := U) hu ht) (agrees (U := V) hv ht)
  intro t ht
  rw [iteratedDeriv_fun_sub (au _ ht).contDiffAt (av _ ht).contDiffAt]
  have tri := abs_sub_le (iteratedDeriv (n+2) u t) 0 (iteratedDeriv (n+2) v t)
  rw [sub_zero,zero_sub,abs_neg] at tri
  exact tri.trans (add_le_add
    ((bu _ ht _ ht _ (Nat.succ_pos _) le_rfl).trans
      (mul_le_of_le_one_right p (unit_derivative (U := U) hu ht)))
    ((bv _ ht _ ht _ (Nat.succ_pos _) le_rfl).trans
      (mul_le_of_le_one_right p (unit_derivative (U := V) hv ht))))

theorem residual (an : AnalyticOnNhd ℝ f seg)
    (bound : ∀ t ∈ seg, |iteratedDeriv (n+2) f t| ≤ M) (B : Piece G)
    (p : 0 ≤ r) (cost : M*(G.hi^B.length)^(n+1) ≤ r) :
    ChartBound (fun t => residue f (line B 0) n (line B t)) r := by
  obtain ⟨g,e⟩ := G.extends_product B.value.property
  have eq := agrees (U := B) e
  have loc : MapsTo g seg seg := fun _ ht => (eq ht) ▸ line_maps B ht
  have dist (t) (ht : t ∈ seg) : |g t-g 0| ≤ G.hi^B.length := by
    rw [←eq ht,←eq zero]
    exact span B _ ht 0 zero
  refine (remainder an bound e.diff loc (fun _ ht => unit_derivative (U := B) e ht)
    dist p cost).congr ?_
  intro t ht
  rw [eq zero]
  exact congrArg (residue f (g 0) n) (eq ht)

end CutOverlaps.History.Cylinder
