module

public import PricePlane.Rules

/-!
# Soundness for any interpretation satisfying the single-step rules

Intermediate price upper bounds are proved, not assumed. At a split
the two subtrees are interpreted on their own actual summands and
auxiliary registers. At a terminal interpolation the split is local to
one corner and is immediately undone.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

universe u

variable {I : Type*} [DecidableEq I] {G : Geometry I} {n : ℕ} {t : I → ℝ}
    {lam merge : ℝ} {T : Table I} {l : List I} {z : ℝ}
    {A : Type u} {X : G.Signal n A} {P : View I}

theorem Interpolate.sound (h : Interpolate G n t lam merge X T l z)
    (F : Rules G n t lam merge) (hx : X ≠ 0) (hr : F.reads X P)
    (done : List I) (hd : (done ++ l).Nodup) (hc : Covers P done T) :
    P (mixed (done ++ l) (fun _ => false)) ≤ z := by
  induction h generalizing done with
  | done T =>
    rw [List.append_nil]
    exact hc _
  | @step T T' l i z k packets prices _ ih =>
    have hi : i ∉ done := fun hm =>
      (List.nodup_append.mp hd).2.2 i hm i List.mem_cons_self rfl
    have he : ((done ++ [i]) ++ l) = done ++ (i::l) := by simp
    rw [← he]
    apply ih (done ++ [i]) (he.symm ▸ hd)
    intro x
    obtain ⟨W,_,cost⟩ := F.split hx hr i (k x) (packets x).valid
    exact (cost.interior hi hc x).trans (prices x)

variable [Fintype I]

theorem Execution.sound (h : Execution G n t lam merge X T l z)
    (F : Rules G n t lam merge) (hx : X ≠ 0) (hr : F.reads X P)
    (hc : Covers P [] T) : P (fun _ => none) ≤ z := by
  induction h generalizing P with
  | finish terminal =>
    have h := terminal.sound F hx hr [] Finset.univ.nodup_toList hc
    have hu : mixed (Finset.univ : Finset I).toList (fun _ => false) =
        fun _ => none := by funext i; simp [mixed]
    simpa only [List.nil_append,hu] using h
  | @fork A X T L R i l u v k proof first second _ _ left right =>
    obtain ⟨W,read,cost⟩ := F.split hx hr i k proof.valid
    have h₁ := left (G.part_ne n proof.valid false hx) (read false)
      (fun x => (cost.endpoint hc false x).trans (first x))
    have h₂ := right (G.part_ne n proof.valid true hx) (read true)
      (fun x => (cost.endpoint hc true x).trans (second x))
    exact le_sub_iff_add_le.mpr ((cost.add _).trans (add_le_add (max_le_max h₁ h₂) le_rfl))

open Real Fintype

/-- The interpretation need only exist at this one copy number. -/
theorem finite_price (hn : 0 < n) (ht : ∀ i, t i ∈ Set.Icc 0 1) (hc : Caps G.cap T)
    (q : Law I) (hm : marginal q = t) (s : ℕ) (F : Rules G n t lam merge)
    {Y : G.Single A} (hy : Y ≠ 0) (hr : F.reads (G.tensorPower n Y) P)
    (hb : ∀ x, P (mixed [] x) ≤ n*T x) :
    P (fun _ => none) ≤ n * (q.mean T + (∑ i, G.cap i) / 2^(s+1) +
      ((s : ℝ)+1) * (lam * (∑ i, log (G.d i)))) + ((s : ℝ)+1)*card I*merge := by
  obtain ⟨u,hu,he⟩ := joint_execution hn ht hc q hm s lam merge Y
  exact (hu.sound F (G.power_ne n hy) hr hb).trans he

end PhasePrices.Plane
