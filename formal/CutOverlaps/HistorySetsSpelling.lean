import CutOverlaps.HistorySetsShape

/-! Equal-length freeness passes to the alphabet of all length-n
maps, even after spelling multiplicities are forgotten. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

omit [Fintype A] in
theorem Free.lists (F : OpenFamily Ω f) (free : Free Ω f) {u v : List A}
    (len : u.length = v.length) (eq : read F u = read F v) : u = v := by
  have onDomain : EqOn (RealMultipliers.word f u) (RealMultipliers.word f v) Ω :=
    (read_word F u).symm.trans ((act_ext.mpr eq).trans (read_word F v))
  let cast := Fin.cast len
  let a : Word A u.length := u.get
  let b : Word A u.length := v.get ∘ cast
  have la : List.ofFn a = u := List.ofFn_get u
  have lb : List.ofFn b = v := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using len
    intro i hi hj
    simp [b,cast]
  have same := free u.length (extend a) (extend b) (by
    rw [composed_word,composed_word,read_extend,read_extend,la,lb]
    exact onDomain)
  rw [read_extend,read_extend] at same
  exact la.symm.trans ((congrArg List.ofFn same).trans lb)

omit [Fintype A] [Nonempty A] in
theorem read_append (F : OpenFamily Ω f) (u v : List A) :
    read F (u ++ v) = read F u * read F v := by simp [read]

omit [Nonempty A] in
theorem list_mem (l : List ↥(level F n)) :
    (l.map Subtype.val).prod ∈ level F (l.length*n) := by
  induction l with
  | nil => simp [level]
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,level_add,List.map_cons,List.prod_cons]
    exact Finset.mul_mem_mul i.property ih

theorem Free.strings (free : Free Ω f) (l r : List ↥(level F n))
    (length : l.length = r.length) (eq : (l.map Subtype.val).prod = (r.map Subtype.val).prod) :
    l = r := by
  induction l generalizing r with
  | nil => simpa using length.symm
  | cons i l ih =>
    cases r with
    | nil => simp at length
    | cons j r =>
      have len := Nat.succ.inj length
      obtain ⟨u,hu,eu⟩ := (mem_level F).mp i.property
      obtain ⟨v,hv,ev⟩ := (mem_level F).mp j.property
      obtain ⟨x,hx,ex⟩ := (mem_level F).mp (list_mem l)
      obtain ⟨y,hy,ey⟩ := (mem_level F).mp (list_mem r)
      have same : u ++ x = v ++ y := free.lists F
        (by rw [List.length_append,List.length_append,hu,hv,hx,hy,len])
        (by rw [read_append,read_append,eu,ev,ex,ey]; exact eq)
      obtain ⟨a,b⟩ := List.append_inj same (hu.trans hv.symm)
      have head : i = j := Subtype.ext (eu.symm.trans ((congrArg (read F) a).trans ev))
      exact congrArg₂ List.cons head (ih r len (ex.symm.trans ((congrArg (read F) b).trans ey)))

theorem Free.blocks (F : OpenFamily Ω f) (free : Free Ω f) (n k : ℕ) :
    Function.Injective (fun w : Word (↥(level F n)) k => (List.ofFn fun i => (w i).val).prod) := by
  intro w v eq
  apply List.ofFn_injective
  apply free.strings
  · simp
  simpa only [List.map_ofFn,Function.comp_def] using eq

end CutOverlaps.History.Sets
