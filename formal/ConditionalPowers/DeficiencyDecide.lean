import Mathlib.Logic.Basic
namespace ConditionalPowers.DeficiencyDecide
theorem same (P Q:Prop) (p:Decidable P) (q:Decidable Q) (e:P↔Q):@decide P p=@decide Q q:=by
  cases p with
  | isTrue hp=>cases q with
               | isTrue _=>rfl
               | isFalse hn=>exact False.elim (hn (e.mp hp))
  | isFalse hn=>cases q with
               | isTrue hq=>exact False.elim (hn (e.mpr hq))
               | isFalse _=>rfl
end ConditionalPowers.DeficiencyDecide
