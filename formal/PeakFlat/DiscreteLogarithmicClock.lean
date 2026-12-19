import PeakFlat.DiscreteClockWords
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A nontrivial discrete real-valued contraction character has a positive
lattice step. Its normalized clock is surjective onto the integers, and
contracting letters have genuinely positive durations. -/
noncomputable section
namespace PeakFlat.DiscreteLogarithmicClock
open Set
variable {G : Type*} [Group G]

def logRange (l : G →* Multiplicative ℝ) : AddSubgroup ℝ where
  carrier := Set.range (fun g=>Multiplicative.toAdd (l g))
  zero_mem' := ⟨1,by dsimp only; rw [map_one]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g*h,by dsimp only; rw [map_mul]; rfl⟩
  neg_mem' := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g⁻¹,by dsimp only; rw [map_inv]; rfl⟩

theorem exists_discrete_logarithmic_clock (l : G →* Multiplicative ℝ)
    [DiscreteTopology (logRange l)] (g₀ : G) (hg₀ : 0<Multiplicative.toAdd (l g₀)) :
    ∃ (τ : ℝ) (clk : G →* Multiplicative ℤ) (step : G),
      0<τ ∧ Function.Surjective clk ∧ clk step=Multiplicative.ofAdd 1 ∧
      (∀ g,Multiplicative.toAdd (l g)=τ*((Multiplicative.toAdd (clk g):ℤ):ℝ)) := by
  let S := logRange l
  let f (g : G) : S := ⟨Multiplicative.toAdd (l g),⟨g,rfl⟩⟩
  have hZero : 0<f g₀ := hg₀
  haveI : Nontrivial S := ⟨⟨f g₀,0,hZero.ne'⟩⟩
  haveI : DiscreteTopology S := ‹DiscreteTopology (logRange l)›
  haveI : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr inferInstance
  obtain ⟨e⟩ := LinearOrderedAddCommGroup.isAddCyclic_iff_nonempty_equiv_int.mp
    (inferInstance : IsAddCyclic S)
  let clk : G →* Multiplicative ℤ :=
    { toFun := fun g=>Multiplicative.ofAdd (e (f g))
      map_one' := by
        change Multiplicative.ofAdd (e (f 1))=Multiplicative.ofAdd 0
        have h : f 1=0 := by apply Subtype.ext; change Multiplicative.toAdd (l 1)=0; rw [map_one]; rfl
        rw [h,map_zero]
      map_mul' := by
        intro g h
        have h' : f (g*h)=f g+f h := by
          apply Subtype.ext
          change Multiplicative.toAdd (l (g*h))=Multiplicative.toAdd (l g)+Multiplicative.toAdd (l h)
          rw [map_mul]
          rfl
        change Multiplicative.ofAdd (e (f (g*h)))=Multiplicative.ofAdd (e (f g)+e (f h))
        rw [h',map_add] }
  have hSurjF (x : S) : ∃ g,f g=x := by
    obtain ⟨g,hg⟩ := x.2
    exact ⟨g,Subtype.ext hg⟩
  have hCS : Function.Surjective clk := by
    intro m
    obtain ⟨g,hg⟩ := hSurjF (e.symm (Multiplicative.toAdd m))
    refine ⟨g,?_⟩
    change Multiplicative.ofAdd (e (f g))=m
    rw [hg,e.apply_symm_apply]
    rfl
  let τ : ℝ := e.symm (1:ℤ)
  have hτ : 0<τ := by
    have H := e.symm.strictMono (show (0:ℤ)<1 by norm_num)
    rw [map_zero] at H
    exact H
  obtain ⟨step,hstep⟩ := hCS (Multiplicative.ofAdd 1)
  refine ⟨τ,clk,step,hτ,hCS,hstep,fun g=>?_⟩
  let n : ℤ := e (f g)
  have h : f g=n • e.symm (1:ℤ) := by
    rw [← map_zsmul]
    simpa only [zsmul_eq_mul,mul_one] using (e.symm_apply_apply (f g)).symm
  have h' : (f g : ℝ)=n • τ := congrArg (fun x : S=>(x:ℝ)) h
  simpa only [zsmul_eq_mul,mul_comm] using h'

theorem clock_ratios_from_discrete_log {I : Type*}
    (l : G →* Multiplicative ℝ) [DiscreteTopology (logRange l)]
    (g₀ : G) (hg₀ : 0<Multiplicative.toAdd (l g₀))
    (g : I → G) (hPos : ∀ i,0<Multiplicative.toAdd (l (g i))) :
    ∃ (r : ℝ) (clk : G→ℤ) (A : G) (d : I→ℕ),
      0<r ∧ r<1 ∧ clk 1=0 ∧ (∀ x y,clk (x*y)=clk x+clk y) ∧ clk A=1 ∧
      (∀ i,0<d i ∧ clk (g i)=d i) ∧
      Real.exp (-(Multiplicative.toAdd (l A)))=r ∧
      ∀ k,clk k=0 → Real.exp (-(Multiplicative.toAdd (l k)))=1 := by
  obtain ⟨τ,c,A,hτ,_,hA,hLaw⟩ := exists_discrete_logarithmic_clock l g₀ hg₀
  let clk (x : G) := Multiplicative.toAdd (c x)
  let d (i : I) := (clk (g i)).toNat
  have hu : clk A=1 := congrArg Multiplicative.toAdd hA
  refine ⟨Real.exp (-τ),clk,A,d,Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ),
    congrArg Multiplicative.toAdd (map_one c),fun x y=>congrArg Multiplicative.toAdd (map_mul c x y),
    hu,?_,?_,?_⟩
  · intro i
    have H := hPos i
    rw [hLaw] at H
    have H' : (0:ℝ)<(clk (g i):ℝ) := by
      exact pos_of_mul_pos_right H hτ.le
    have Hi : 0<clk (g i) := by exact_mod_cast H'
    exact ⟨(by dsimp only [d]; omega),(Int.toNat_of_nonneg Hi.le).symm⟩
  · have H := hLaw A
    change Multiplicative.toAdd (l A)=τ*(clk A:ℝ) at H
    simp only [H,hu,Int.cast_one,mul_one]
  · intro k hk
    have H := hLaw k
    change Multiplicative.toAdd (l k)=τ*(clk k:ℝ) at H
    simp only [H,hk,Int.cast_zero,mul_zero,neg_zero,Real.exp_zero]

#print axioms clock_ratios_from_discrete_log
#print axioms exists_discrete_logarithmic_clock
end PeakFlat.DiscreteLogarithmicClock
