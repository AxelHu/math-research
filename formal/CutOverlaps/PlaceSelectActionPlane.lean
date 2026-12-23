import CutOverlaps.PlaceSelectActionChosen
import CutOverlaps.PlaceSelectActionBright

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
variable [Fintype A] [Nonempty A] {s : ℝ}

def Arithmetic (G : Finset Mat) : Prop :=
  ∃ S : Subring ℂ, Places.Narrow ↑S ∧ ∀ X ∈ G, ∀ i j, X i j ∈ S

theorem arithmetic (G : Finset Mat)
    (cut : ∀ T : Set ℂ, T.Finite → Places.Narrow (↑(Subring.closure T) : Set ℂ)) :
    Arithmetic G := by
  let T : Set ℂ := Set.range (fun p : (↥G) × Fin 2 × Fin 2 => p.1.val p.2.1 p.2.2)
  exact ⟨Subring.closure T,cut T (finite_range _),fun X hx i j =>
    Subring.subset_closure ⟨(⟨X,hx⟩,i,j),rfl⟩⟩

theorem Match.retains (q : Match G (letters F)) (ir : Irreducible G) (ar : Arithmetic G)
    (nr : ¬ AllReal Ω f) (c : Core F K) (hs : 0 ≤ s) : Sets.Retains F K 2 s := by
  obtain ⟨S,na,inc⟩ := ar
  obtain ⟨L,k,C,p,select⟩ := Twist.select G q.valid (q.bright ir nr) S na inc
  obtain ⟨B,hB,run⟩ := c.append_cost hs L p k
  refine ⟨k,B,hB,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp run
  filter_upwards [eventually_ge_atTop (N+L+1)] with m hm
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+L := ⟨m-L,by omega⟩
  obtain ⟨X,rep,len,inj⟩ := q.readings n
  obtain ⟨E,sub,w,go⟩ := select n X (level F n) (fun i => scale K i ^ s) len inj
    (fun i _ => Real.rpow_nonneg (scale_nonneg K i) s)
  obtain ⟨count,hcost⟩ := hN n (by omega) E sub w
  obtain ⟨M,hM,free,good⟩ := go L le_rfl
  obtain ⟨u,hu,l⟩ := (q.layers L).1 _ hM
  obtain ⟨new,keep⟩ := hcost u hu
  obtain ⟨i,j,a,b⟩ := good count
  exact ⟨_,new,chosen l (fun _ hi => rep _ (sub hi)) free (by omega) new i j b (fun _ => a),keep⟩

end Projective

end CutOverlaps.PlaceSelect
