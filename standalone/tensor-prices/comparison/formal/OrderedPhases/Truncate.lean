module

public import OrderedPhases.Ports

@[expose] public section

/-!
# Exact truncation in normalized free groups

For a support with a cover by at most n+2 isolating sets per player,
ordered lifting is equivalent to lifting modulo the (n+2)-nd lower
central subgroup in every normalized alphabet group. This does not
bound the length of the free word. When n=0 the truncated condition
is precisely equality of the column counts.
-/

namespace OrderedPhases

variable {X D J : Type*} [DecidableEq D] (L : J → X → D) (b : D)

/-- All letters at j can be realized while the questions in S are held
at the reference letter. -/
def Isolates (j : J) (S : Set J) : Prop :=
  ∀ a, ∃ x, L j x = a ∧ ∀ k ∈ S, L k x = b

def Cover (n : ℕ) : Prop :=
  ∀ j, ∃ S T : Set J, ∃ sets : List (Set J), sets.length ≤ n ∧
    Isolates L b j S ∧ Isolates L b j T ∧ (∀ U ∈ sets, Isolates L b j U) ∧
    ∀ k, k ≠ j → k ∈ unionOf (S :: T :: sets)

theorem isolate_port {j : J} {S : Set J} (h : Isolates L b j S) :
    port (image (code L (symbol b))) j S = ⊤ := by
  apply top_unique
  rw [← FreeGroup.closure_range_of]
  apply Subgroup.closure_le _ |>.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨x,hx,hx'⟩ := h a.val
  obtain ⟨y,hy,hy'⟩ := h b
  refine ⟨_,pair_mem (code L (symbol b)) x y,?_,fun k hk => ?_⟩
  · simp [code,symbol,hx,hy,a.property]
  simp [code,symbol,hx' k hk,hy' k hk]

theorem separated [Finite J] {n : ℕ} (hc : Cover L b n)
    {g : J → FreeGroup (Letters b)}
    (hg : ∀ j, g j ∈ lowerCentralSeries _ (n+1)) :
    g ∈ ⁅image (code L (symbol b)),image (code L (symbol b))⁆ := by
  classical
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro j
  obtain ⟨S,T,sets,hl,hs,ht,hu,hk⟩ := hc j
  have h := port_derived _ j S T sets (isolate_port L b hs) (isolate_port L b ht)
    (fun u h => isolate_port L b (hu u h))
  exact port_single hk (h (lowerCentralSeries_antitone (Nat.add_le_add_right hl 1) (hg j)))

variable [Fintype X] [DecidableEq X]

/-- A zero-count correction is allowed before testing the nilpotent
quotient. Only a bounded number of lower central layers is inspected. -/
def Truncated (n : ℕ) : Prop :=
  ∀ w : Word X, count w ∈ relations L →
    ∃ v : Word X, count v = count w ∧
      ∀ j, readWord (code L (symbol b)) v j ∈ lowerCentralSeries _ (n+1)

theorem truncated_zero [Fintype D] : Truncated L b 0 :=
  fun w hw => ⟨w,rfl,enters_commutator L (symbol b) hw⟩

theorem truncated_iff [Finite J] [Nonempty J] [Fintype D] [Nonempty X]
    {n : ℕ} (hc : Cover L b n) : Truncated L b n ↔ Lifts L := by
  constructor
  · intro h z hz
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨w,hw,_⟩ := reference_word x₀ z (total_zero hz)
    obtain ⟨v,hv,he⟩ := h w (hw.symm ▸ hz)
    obtain ⟨t,ht,hc⟩ := splice _ (w := v) (separated L b hc he)
    exact ⟨t,(symbol_iff L b t).mp ht,hc.trans (hv.trans hw)⟩
  intro h w hw
  obtain ⟨v,hv,he⟩ := h _ hw
  refine ⟨v,he,fun j => ?_⟩
  rw [(symbol_iff L b v).mpr hv]
  exact Subgroup.one_mem _

theorem two_set_lift [Finite J] [Nonempty J] [Fintype D] [Nonempty X]
    (hc : Cover L b 0) : Lifts L :=
  (truncated_iff L b hc).mp (truncated_zero L b)

end OrderedPhases
