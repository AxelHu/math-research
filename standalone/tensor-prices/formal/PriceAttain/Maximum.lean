module

public import PriceAttain.Profile

/-! Taking the pointwise maximum of profiles without cancellations. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

variable {Y : Type*} [Fintype Y]

variable {Z : Type*} [Fintype Z] {S : Finset (X → K)} {T : Finset (Y → K)}
  {U : Finset (Z → K)} {h k : ℕ → ℕ}

def Supports (S : Finset (X → K)) (p m : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ f : (Fin m → X → K) → UnitAddCircle, (∀ x, p • f x = 0) ∧ Profile (readings m S) f h

theorem Supports.congr (hf : Supports S p m h) (he : ∀ j, 0 < j → h j = k j) :
    Supports S p m k := by
  obtain ⟨f,ht,hf⟩ := hf
  exact ⟨f,ht,hf.congr he⟩

theorem supports_zero : Supports S p m (fun _ => 0) := by
  refine ⟨0,by simp,fun j _ => height_zero ?_⟩
  have he : dd j (0 : (Fin m → X → K) → UnitAddCircle) = 0 := by
    have hz : eval (0 : (Fin m → X → K) → UnitAddCircle) = 0 := eval_ext (fun _ => rfl)
    funext x
    rw [dd,hz]
    rfl
  rw [he]
  exact local_zero _

theorem Supports.increase [NeZero m] {b : ℕ} (hf : Supports S p m h)
    (hm : m ≤ b) : Supports S p b h := by
  let u := Fin.castLE hm
  let v := Function.invFun u
  have hu : Function.Injective u := fun i j he => Fin.ext (congrArg (@Fin.val b) he)
  obtain ⟨f,ht,hf⟩ := hf
  exact ⟨_,fun _ => ht _,hf.pull (reindex u) (reindex v) (reindex_reads _) (reindex_reads _)
    (fun x => funext fun j => congrArg x (Function.leftInverse_invFun hu j))⟩

theorem Retains.supports (A : Retains U S) (hf : Supports S p m h) : Supports U p m h := by
  obtain ⟨f,ht,hf⟩ := hf
  exact ⟨_,fun _ => ht _,hf.pull (axes m A.get) (axes m A.put) (A.reads_get.axes m)
    (A.reads_put.axes m) (fun x => funext fun j => A.section_eq (x j))⟩

/-- Positive-order differences remove the constant contribution of the
complementary phase on either section. -/
theorem Retains.maximum (A : Retains U S) (B : Retains U T)
    (hA : ∀ y, A.get (B.put y) = 0) (hB : ∀ x, B.get (A.put x) = 0)
    (hf : Supports S p m h) (hg : Supports T p m k) :
    Supports U p m (fun j => max (h j) (k j)) := by
  obtain ⟨f,hft,hf⟩ := hf
  obtain ⟨g,hgt,hg⟩ := hg
  let F := f ∘ axes m A.get
  let G := g ∘ axes m B.get
  have hF : Profile (readings m U) F h := hf.pull (axes m A.get) (axes m A.put)
    (A.reads_get.axes m) (A.reads_put.axes m) (fun x => funext fun j => A.section_eq (x j))
  have hG : Profile (readings m U) G k := hg.pull (axes m B.get) (axes m B.put)
    (B.reads_get.axes m) (B.reads_put.axes m) (fun x => funext fun j => B.section_eq (x j))
  refine ⟨F+G,fun x => ?_,?_⟩
  · simp only [Pi.add_apply,F,G,Function.comp_apply,smul_add,hft,hgt,zero_add]
  intro j hj
  have hjf := hF j hj
  have hjg := hG j hj
  refine ⟨?_,?_,?_⟩
  · rw [dd_sum_pair]
    exact AtMost.add hjf.1 hjg.1
  · intro hz
    change max (h j) (k j) = 0 at hz
    rw [dd_sum_pair]
    exact (hjf.2.1 (by omega)).add (hjg.2.1 (by omega))
  intro t b hb hd
  refine max_le ?_ ?_
  · refine hf.restrict (axes m A.put) (A.reads_put.axes m) hj ?_ ⟨b,hb,hd⟩
    apply dd_section (axes m A.get) (axes m A.put)
      (fun x => funext fun i => A.section_eq (x i)) _ hj
    intro y
    change g (axes m B.get (axes m A.put y)) = g (axes m B.get 0)
    rw [map_zero]
    exact congrArg g (funext fun i => hB (y i))
  refine hg.restrict (axes m B.put) (B.reads_put.axes m) hj ?_ ⟨b,hb,hd⟩
  rw [add_comm F G]
  apply dd_section (axes m B.get) (axes m B.put)
    (fun x => funext fun i => B.section_eq (x i)) _ hj
  intro y
  change f (axes m A.get (axes m B.put y)) = f (axes m A.get 0)
  rw [map_zero]
  exact congrArg f (funext fun i => hA (y i))

end PhasePrices.Attain
