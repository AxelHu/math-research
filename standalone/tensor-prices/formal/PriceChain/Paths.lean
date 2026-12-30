module
public import PriceChain.Count

@[expose] public section

/-!
# Recording arbitrary pencils by finite trajectories

The two initial forms may be singular and nonsymmetric. Work directly
with length-n trajectories to zero, including the terminal zero and
extending by zeros. Inside that space take the symmetry locus of the
first form at position zero. Keeping whole trajectories avoids the
choice of a successor and both radical quotients.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (C D : Form K X) (n : ℕ)

def Step (u v : X) : Prop := ∀ z, D u z = C v z ∧ D z u = C z v

structure Path (x : ℕ → X) : Prop where
  stop : ∀ i, n ≤ i → x i = 0
  step : ∀ i, Step C D (x i) (x (i+1))

variable {C D n} {x y : ℕ → X}

lemma zero_path (C D : Form K X) (n : ℕ) : Path C D n 0 where
  stop _ _ := rfl
  step _ _ := by simp

lemma Path.add (hx : Path C D n x) (hy : Path C D n y) : Path C D n (x+y) where
  stop i hi := by rw [Pi.add_apply,hx.stop _ hi,hy.stop _ hi,add_zero]
  step i z := by
    simp only [Pi.add_apply,map_add,LinearMap.add_apply]
    exact ⟨congrArg₂ (· + ·) (hx.step i z).1 (hy.step i z).1,
      congrArg₂ (· + ·) (hx.step i z).2 (hy.step i z).2⟩

lemma Path.smul (hx : Path C D n x) (c : K) : Path C D n (c • x) where
  stop i hi := by rw [Pi.smul_apply,hx.stop _ hi,smul_zero]
  step i z := by
    simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply]
    exact ⟨congrArg (c • ·) (hx.step i z).1,congrArg (c • ·) (hx.step i z).2⟩

lemma Path.tail (hx : Path C D n x) (j : ℕ) : Path C D n (fun i => x (i+j)) where
  stop i hi := hx.stop _ (by omega)
  step i z := by rw [Nat.succ_add]; exact hx.step (i+j) z

lemma Path.slide (hx : Path C D n x) (hy : Path C D n y) (i j : ℕ) :
    C (x i) (y j) = C (x (i+j)) (y 0) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [← (hy.step j (x i)).2, (hx.step i (y j)).1, ih, Nat.succ_add, Nat.add_succ]

def active (C D : Form K X) (n : ℕ) : Submodule K (ℕ → X) where
  carrier := {x | Path C D n x ∧ ∀ y, Path C D n y → C (x 0) (y 0) = C (y 0) (x 0)}
  zero_mem' := ⟨zero_path .., fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hxs⟩ ⟨hy,hys⟩
    exact ⟨hx.add hy,fun z hz => by
      rw [Pi.add_apply,map_add,LinearMap.add_apply,map_add,hxs _ hz,hys _ hz]⟩
  smul_mem' := by
    rintro c x ⟨hx,hxs⟩
    exact ⟨hx.smul c,fun z hz => by
      rw [Pi.smul_apply,map_smul,LinearMap.smul_apply,map_smul,hxs _ hz]⟩

def point (C D : Form K X) (n i : ℕ) : active C D n →ₗ[K] X :=
  (LinearMap.proj i).comp (active C D n).subtype

lemma point_eq (u : active C D n) (i : ℕ) : point C D n i u = u.val i := rfl

instance active_finite [FiniteDimensional K X] : FiniteDimensional K (active C D n) := by
  let f : active C D n →ₗ[K] (Fin n → X) := LinearMap.pi fun i => point C D n i.val
  refine FiniteDimensional.of_injective f ?_
  intro u v h
  apply Subtype.ext
  funext i
  by_cases hi : i < n
  · exact congrFun h ⟨i,hi⟩
  exact (u.property.1.stop i (by omega)).trans (v.property.1.stop i (by omega)).symm

def moments (C D : Form K X) (n : ℕ) : Series K (active C D n) :=
  fun i => C.comp (point C D n i) (point C D n 0)

lemma moments_apply (i : ℕ) (x y : active C D n) :
    moments C D n i x y = C (x.val i) (y.val 0) := rfl

lemma tail_mem {x : ℕ → X} (hx : x ∈ active C D n) (i : ℕ) :
    (fun j => x (j+i)) ∈ active C D n := by
  refine ⟨hx.1.tail i,fun y hy => ?_⟩
  dsimp only
  rw [← hx.1.slide hy 0 i]
  have hh := hx.2 _ (hy.tail i)
  simp only [Nat.zero_add] at hh
  rw [hh,Nat.zero_add,hy.slide hx.1 0 i,Nat.zero_add]

theorem moments_symm (C D : Form K X) (n i : ℕ) : (moments C D n i).IsSymm := by
  constructor
  intro u v
  have h := v.property.2 _ (u.property.1.tail i)
  simp only [Nat.zero_add] at h
  rw [moments_apply,moments_apply,← h,v.property.1.slide u.property.1,Nat.zero_add]

theorem moments_stop (C D : Form K X) (n : ℕ) :
    ∃ m, ∀ i, m ≤ i → moments C D n i = 0 := by
  refine ⟨n,fun i hi => ?_⟩
  ext x y
  rw [moments_apply,x.property.1.stop i hi,map_zero]
  rfl

def traceRecord (C D : Form K X) (n : ℕ) : Record (moments C D n) C where
  pos i x := x.val i
  pairing i j x y := x.property.1.slide y.property.1 i j
  shift y := ⟨⟨_,tail_mem y.property 1⟩,fun _ => rfl⟩

end
end PhasePrices.Chain
