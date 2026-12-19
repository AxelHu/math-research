import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib

/-! A stationary coupling extends to a path with that same law on every
consecutive pair, by regular conditional probability. -/
noncomputable section
namespace MultiplicativeConvolutions.StationaryCouplingTrajectory
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem map_compProd_comap (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel B B) [IsMarkovKernel K] (f : A→B) (hf : Measurable f) :
    (μ ⊗ₘ K.comap f hf).map (fun x=> (f x.1,x.2))=(μ.map f) ⊗ₘ K := by
  have hm : Measurable (fun x : A×B=>(f x.1,x.2)) := (hf.comp measurable_fst).prodMk measurable_snd
  ext U hU
  rw [Measure.map_apply hm hU, Measure.compProd_apply (hm hU), Measure.compProd_apply hU,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hU) hf]
  congr 1

variable {Z : Type*} [MeasurableSpace Z] (K : Kernel Z Z) [IsMarkovKernel K]
  (μ : Measure Z) [IsProbabilityMeasure μ]

def lastAt (n : ℕ) (x : Finset.Iic n→Z) : Z := x ⟨n,Finset.mem_Iic.mpr le_rfl⟩
theorem measurable_lastAt (n : ℕ) : Measurable (lastAt (Z:=Z) n) := measurable_pi_apply _

def stepKernel (n : ℕ) : Kernel (Finset.Iic n→Z) Z := K.comap (lastAt n) (measurable_lastAt n)
instance (n : ℕ) : IsMarkovKernel (stepKernel K n) := by unfold stepKernel; infer_instance

def stationaryPath : Measure (ℕ→Z) := Kernel.trajMeasure (X:=fun _=>Z) μ (stepKernel K)
instance : IsProbabilityMeasure (stationaryPath K μ) := by unfold stationaryPath; infer_instance

omit [IsProbabilityMeasure μ] in
theorem initial_law : (stationaryPath K μ).map (fun x=>x 0)=μ := by
  have h := Kernel.traj_map_frestrictLe (X:=fun _=>Z) (κ:=stepKernel K) 0 0
  rw [Kernel.partialTraj_self] at h
  unfold stationaryPath Kernel.trajMeasure
  rw [show (fun x : ℕ→Z=>x 0)=lastAt 0 ∘ frestrictLe 0 by rfl,
    ←Measure.map_map (measurable_lastAt _) (by fun_prop),
    Measure.map_comp _ _ (by fun_prop), h]
  simp only [Measure.id_comp]
  rw [Measure.map_map (measurable_lastAt _) (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0=>Z)).symm.measurable]
  exact Measure.map_id

theorem adjacent_law_from_marginal (n : ℕ) :
    (stationaryPath K μ).map (fun x=>(x n,x (n+1)))=
      ((stationaryPath K μ).map (fun x=>x n)) ⊗ₘ K := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _=>Z) (μ₀:=μ) (κ:=stepKernel K) (a:=n)
  change (stationaryPath K μ).map (frestrictLe n) ⊗ₘ stepKernel K n =
      (stationaryPath K μ).map (fun x=>(frestrictLe n x,x (n+1))) at h
  let f : (Finset.Iic n→Z)×Z→Z×Z := fun x=>(lastAt n x.1,x.2)
  have hf : Measurable f := ((measurable_lastAt n).comp measurable_fst).prodMk measurable_snd
  have hf' : Measurable (fun x : ℕ→Z=>(frestrictLe n x,x (n+1))) := by fun_prop
  have hQ : IsProbabilityMeasure ((stationaryPath K μ).map (frestrictLe n)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [show (fun x : ℕ→Z=>(x n,x (n+1)))=f ∘ (fun x=>(frestrictLe n x,x (n+1))) by rfl,
    ← Measure.map_map hf hf', ← h]
  unfold stepKernel
  rw [map_compProd_comap _ K _ (measurable_lastAt n),
    Measure.map_map (measurable_lastAt n) (by fun_prop)]
  rfl

theorem all_marginals (hK : K ∘ₘ μ=μ) (i : ℕ) :
    (stationaryPath K μ).map (fun x=>x i)=μ := by
  induction i with
  | zero => exact initial_law K μ
  | succ i ih =>
    have h := congrArg (fun q : Measure (Z×Z)=>q.map Prod.snd) (adjacent_law_from_marginal K μ i)
    change ((stationaryPath K μ).map (fun x=>(x i,x (i+1)))).map Prod.snd =
      (((stationaryPath K μ).map (fun x=>x i)) ⊗ₘ K).map Prod.snd at h
    rw [Measure.map_map measurable_snd (by fun_prop),ih,←Measure.snd, Measure.snd_compProd,hK] at h
    exact h

variable [StandardBorelSpace Z] [Nonempty Z]

set_option maxHeartbeats 1200000 in
theorem stationary_coupling_path (π : Measure (Z×Z)) [IsProbabilityMeasure π]
    (hF : π.map Prod.fst=μ) (hS : π.map Prod.snd=μ) :
    ∃ ν : Measure (ℕ→Z), IsProbabilityMeasure ν ∧
      (∀ i,ν.map (fun x=>x i)=μ) ∧ (∀ i,ν.map (fun x=>(x i,x (i+1)))=π) := by
  let L := condDistrib Prod.snd Prod.fst π
  have hL : L ∘ₘ μ=μ := by
    unfold L
    calc
      _ = condDistrib Prod.snd Prod.fst π ∘ₘ (π.map Prod.fst) := congrArg (fun Q : Measure Z=>condDistrib Prod.snd Prod.fst π ∘ₘ Q) hF.symm
      _ = _ := (condDistrib_comp_map measurable_fst.aemeasurable measurable_snd.aemeasurable).trans hS
  refine ⟨stationaryPath L μ,inferInstance,all_marginals L μ hL,?_⟩
  intro i
  rw [adjacent_law_from_marginal,all_marginals L μ hL,←hF]
  unfold L
  rw [compProd_map_condDistrib measurable_snd.aemeasurable]
  exact Measure.map_id

end MultiplicativeConvolutions.StationaryCouplingTrajectory
