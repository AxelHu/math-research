import CutOverlaps.PlaceSelectActionPlane

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

open DistinctPressure.Pressure
variable [Fintype A] [Nonempty A] {s D : ℝ}

/-- When all multipliers are real, the connector can have a length
depending on the selected set. The table is finite, so the final
pressure estimate can be made uniform before invoking selection. -/
theorem Match.available (q : Match G (letters F)) (ir : Irreducible G) (ar : Arithmetic G)
    (c : Core F K) (hs : 0 ≤ s) (pos : 0 < pressure K F s) : Available F K 1 s := by
  obtain ⟨S,na,inc⟩ := ar
  obtain ⟨k,C,p,H,held,select⟩ := PlaceSelect.select G q.valid (q.dense ir) S na inc
  intro N B
  have run : ∀ᶠ n : ℕ in atTop, ∀ M ∈ H, ∃ L : ℕ, ∃ a ∈ level F L, Lift M a ∧
      ∀ E ⊆ level F n, C * Z K F s n ≤ ((n:ℝ)+1)^k * part E (scale K) s →
        2 ≤ E.card ∧ B ≤ part (append E a) (scale K) s := by
    rw [eventually_all_finset]
    intro M h
    obtain ⟨L,hL⟩ := Twist.find_layer (held M h)
    obtain ⟨a,ha,l⟩ := (q.layers L).1 _ hL
    obtain ⟨D,d,all⟩ := c.append_cost hs L p k
    obtain ⟨m,g⟩ := eventually_atTop.mp (c.retained_growth hs pos d k B)
    filter_upwards [all,eventually_ge_atTop m] with n gain big
    refine ⟨L,a,ha,l,?_⟩
    intro E sub w
    obtain ⟨count,hcost⟩ := gain E sub w
    exact ⟨count,(g (n+L) (by omega) _ (hcost a ha).2).le⟩
  obtain ⟨n,cost,large⟩ := (run.and (eventually_ge_atTop (N+1))).exists
  obtain ⟨X,rep,len,inj⟩ := q.readings n
  obtain ⟨E,sub,M,hM,w,free,good⟩ := select n X (level F n) (fun i => scale K i ^ s) len inj
    (fun i _ => Real.rpow_nonneg (scale_nonneg K i) s)
  obtain ⟨L,a,ha,l,g⟩ := cost M hM
  obtain ⟨count,keep⟩ := g E sub w
  obtain ⟨i,j,b⟩ := good count
  have new := append_mem sub ha
  exact ⟨n+L,by omega,_,new,chosen l (fun _ hi => rep _ (sub hi)) free (by omega) new i j b
    (by norm_num),keep⟩

theorem Match.selects (q : Match G (letters F)) (ir : Irreducible G) (ar : Arithmetic G)
    (c : Core F K) (cases : D = 1 ∨ D = 2 ∧ ¬ AllReal Ω f) : Selects F K D := by
  intro s hs _ pos
  rcases cases with rfl | ⟨rfl,nr⟩
  · exact q.available ir ar c hs.le pos
  exact (q.retains ir ar nr c hs.le).available c hs.le pos

end Projective

end CutOverlaps.PlaceSelect
