import DelayedFibres.Noise
import DiagonalDimension.Diminishing

/-! Independent postprocessing cannot increase the cost of revealing a finer key. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)

variable (k : Ω → K) (f : Ω → X) (g : Ω → Y)
variable {Γ J : Type*} [Fintype Γ] (ν : Law Γ) (φ : Y → Γ → J)

theorem processing :
    CE (indep μ ν) (fun p => k p.1) (fun p => φ (g p.1) p.2) -
    CE (indep μ ν) (finer (fun p => k p.1) (fun p => f p.1)) (fun p => φ (g p.1) p.2) ≤
      CE μ k g - CE μ (finer k f) g := by
  let key (p : Ω × Γ) := k p.1
  let detail (p : Ω × Γ) := f p.1
  let out (p : Ω × Γ) := φ (g p.1) p.2
  have h₁ := CE_exchange (indep μ ν) key detail out
  have h₂ := CE_exchange μ k f g
  have h₃ : CE (indep μ ν) key detail = CE μ k f := (maps_fst μ ν).ce k f
  have h₄ : CE μ (finer k g) f ≤ CE (indep μ ν) (finer key out) detail := by
    rw [← CE_split μ ν (finer k g) id f]
    apply CE_coarse
    intro x y he
    have hk : k x.1 = k y.1 := (Prod.mk.inj (Prod.mk.inj he).1).1
    have hg : g x.1 = g y.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
    have hν : x.2 = y.2 := (Prod.mk.inj he).2
    exact Prod.ext hk (congrArg₂ φ hg hν)
  change CE (indep μ ν) key out - CE (indep μ ν) (finer key detail) out ≤ _
  linarith only [h₁, h₂, h₃, h₄]

end DelayedFibres
