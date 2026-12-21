import CutOverlaps.AbsoluteClocks

noncomputable section

/-! Transfer the relative mesh to the true absolute
coordinates at the final random level. -/

open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {s : A → RatioMark K}
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S) (r : ClockRange s)
    (c : A → Space K) (p : Fin m → Law (Path A))

theorem clock_room (x : Samples p) :
    (a.frames s c).stop ((a.frames s c).marks p x) ≤ r.horizon N :=
  a.room r (fun j => Rectangle.value p j x)

theorem ready {d : ℕ} (hd : r.long N d) (sep : gap s c n d) {i : ℕ} (hi : i ∈ S) :
    (a.frames s c).ready p (a.pick i) := by
  intro x j k _
  let z := (p (a.pick i)).value j
  let w := (p (a.pick i)).value k
  let u := (a.frames s c).marks p x
  let f := before u (a.pick i).val
  let y := Affine.point (RatioMark.linear s) c n
  have eq (t : Path A) :
      (a.frames s c).field p x (a.pick i) t = f.act (y t) := by
    change f.act (Affine.point _ _ (a.len (a.pick i)) t) = _
    rw [a.tested i hi]
  rw [eq,eq]
  rcases sep z w with same|far
  · exact Or.inl (congrArg f.act same)
  have room : f.level + d ≤ (before u m).level :=
    a.enough r (fun l => Rectangle.value p l x) i hi hd
  exact Or.inr (far.trans_le (carry f room (y z) (y w)))

end CutOverlaps.Dictionary.Layout

/-! The specific surveys used by the delay argument,
with no external choice of finite tuples or clocks. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
namespace CutOverlaps.Dictionary
open Transfer Lags Layout

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) {c : A → Space K}
    (norm : normalized s c) {t b m d : ℕ}

def canonical (pn : 0 < t*b) (pm : 0 < m) (hd : r.long (8*(t*b)*m) d)
    (sep : gap s c (t*b) d) :
    Series p (RatioMark.linear s) c (RatioMark.timeOf s) b t (Draws.plan pn m) where
  trial u := (Divide.layout u pm).survey s c hp norm
  horizon := r.horizon (8*(t*b)*m)
  room u := (Divide.layout u pm).clock_room r c _
  ready := by
    intro u i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (Divide.layout u pm).ready r c _ hd sep hj

end CutOverlaps.Dictionary
