module

public import PriceAttain.Bounds
public import PriceDescent.Profile
public import PriceDescent.Exact

/-! Reading all joint representative degrees and combining independent inputs. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {G H G' H' T : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup G'] [AddCommGroup H'] [AddCommGroup T]
variable {I J : Type*} [Fintype I] [Fintype J]
variable {L : I → G →+ H} {L' : J → G' →+ H'}
variable {f g : G → UnitAddCircle} {n m d r : ℕ}

/-- A representative attains the indicated degree, and none has smaller
degree. At zero, we also record explicit locality. -/
def Height (L : I → G →+ H) (f : G → UnitAddCircle) (n : ℕ) : Prop :=
  (∃ g, Local L g ∧ DegreeLT (n+1) (f-g)) ∧
  (n = 0 → Local L f) ∧
    ∀ t : ℕ, ∀ g, Local L g → DegreeLT (t+1) (f-g) → n ≤ t

/-- The initial entry h 0 is deliberately ignored. -/
def Profile (L : I → G →+ H) (f : G → UnitAddCircle) (h : ℕ → ℕ) : Prop :=
  ∀ j, 0 < j → Height (fun i => axes j (L i)) (dd j f) (h j)

def plateau (d n j : ℕ) : ℕ := if j ≤ d then n else 0

theorem height_zero (hl : Local L f) : Height L f 0 :=
  ⟨⟨f,hl,by rw [sub_self]; exact zero_degree _⟩,fun _ => hl,
    fun _ _ _ _ => Nat.zero_le _⟩

theorem profile_plateau (hp : Plateau L f d n) (hn : 0 < n) :
    Profile L f (plateau d n) := by
  intro j hj
  obtain ⟨hd,hl,hh⟩ := hp.2.2 j hj
  by_cases h : j ≤ d
  · rw [plateau,ite_eq_left h]
    refine ⟨⟨0,local_zero _,by rwa [sub_zero]⟩,fun hz => (hn.ne' hz).elim,?_⟩
    intro t g hg ht
    by_contra! hlt
    apply hl h
    refine ⟨g,hg,?_⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact degree_mono ht (by omega)
  rw [plateau,ite_eq_right h]
  exact height_zero (hh (by omega))

theorem Exact.plateau_self (h : Exact L f d d) (hd : 0 < d) : Plateau L f d d :=
  plateau_of_endpoints hd h.1.2.1 (fun he => h.2 (joint_terminal hd le_rfl he)) h.1.1

variable {h h' : ℕ → ℕ}

theorem Profile.congr (hf : Profile L f h) (he : ∀ j, 0 < j → h j = h' j) :
    Profile L f h' := by
  intro j hj
  rw [← he j hj]
  exact hf j hj


def AtMost (L : I → G →+ H) (f : G → UnitAddCircle) (n : ℕ) : Prop :=
  ∃ a, Local L a ∧ DegreeLT (n+1) (f-a)

theorem AtMost.pull (U : G' →+ G) (hu : Reads L' U L)
    (hf : AtMost L f n) : AtMost L' (f ∘ U) n := by
  obtain ⟨a,ha,hd⟩ := hf
  refine ⟨a ∘ U,hu.pull ha,?_⟩
  change DegreeLT (n+1) ((f-a) ∘ U)
  exact degree_pull U hd

theorem Height.minimal (hf : Height L f n) (hg : AtMost L f m) : n ≤ m := by
  obtain ⟨a,ha,hd⟩ := hg
  exact hf.2.2 m a ha hd

theorem Height.pull (U : G' →+ G) (V : G →+ G') (hu : Reads L' U L) (hv : Reads L V L')
    (hs : ∀ x, U (V x) = x) (hf : Height L f n) : Height L' (f ∘ U) n := by
  refine ⟨AtMost.pull U hu hf.1,fun h₀ => hu.pull (hf.2.1 h₀),?_⟩
  intro t b hb ht
  apply hf.minimal
  have he : (f ∘ U) ∘ V = f := funext fun x => congrArg f (hs x)
  rw [← he]
  exact AtMost.pull V hv ⟨b,hb,ht⟩

theorem Profile.pull (U : G' →+ G) (V : G →+ G') (hu : Reads L' U L) (hv : Reads L V L')
    (hs : ∀ x, U (V x) = x) (hf : Profile L f h) : Profile L' (f ∘ U) h := by
  intro j hj
  have he : dd j (f ∘ U) = (dd j f) ∘ axes j U := funext fun x => dd_pullback f U x
  rw [he]
  exact (hf j hj).pull (axes j U) (axes j V) (hu.axes j) (hv.axes j)
    fun x => funext fun i => hs (x i)

theorem AtMost.add (hf : AtMost L f n) (hg : AtMost L g m) :
    AtMost L (f+g) (max n m) := by
  obtain ⟨a,ha,hd⟩ := hf
  obtain ⟨b,hb,he⟩ := hg
  refine ⟨a+b,ha.add hb,?_⟩
  rw [show f+g-(a+b) = (f-a)+(g-b) by abel]
  exact degree_add (degree_mono hd (le_max_left _ _)) (degree_mono he (le_max_right _ _))

theorem Profile.restrict (V : G' →+ G) (hv : Reads L' V L)
    {g : G' → UnitAddCircle} (hf : Profile L' g h) (hj : 0 < r)
    (he : dd r f ∘ axes r V = dd r g)
    (hb : AtMost (fun i => axes r (L i)) (dd r f) n) : h r ≤ n := by
  apply (hf r hj).minimal
  rw [← he]
  exact hb.pull (axes r V) (hv.axes r)

theorem dd_sum_pair (f g : G → UnitAddCircle) (r : ℕ) :
    dd r (f+g) = dd r f + dd r g := by
  funext x
  simp only [dd, eval_add, LinearMap.add_apply, Pi.add_apply]

theorem dd_section {g : G' → UnitAddCircle} (U : G →+ G') (V : G' →+ G)
    (hs : ∀ y, U (V y) = y) (hz : ∀ y, f (V y) = f 0) (hr : 0 < r) :
    dd r (g ∘ U + f) ∘ axes r V = dd r g := by
  have he : (g ∘ U + f) ∘ V = g + (fun _ => f 0) := by
    funext y
    simp [hs,hz]
  have hzero : dd r (fun _ : G' => f 0) = 0 := by
    have hh : (fun _ : G' => f 0) = f ∘ (0 : G' →+ G) := rfl
    rw [hh]
    funext x
    rw [dd_pullback]
    exact dd_vanish _ _ ⟨⟨0,hr⟩,rfl⟩
  funext x
  change dd r (g ∘ U + f) (fun i => V (x i)) = _
  rw [← dd_pullback,he,dd_sum_pair,hzero,add_zero]

end PhasePrices.Attain
