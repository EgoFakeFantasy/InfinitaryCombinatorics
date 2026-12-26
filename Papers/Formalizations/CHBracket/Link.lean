import Formalizations.CHBracket.Weave

/-!
# The common prefix and tail determine the whole order

The equations include the value of each used collapse slot.
The proof of order reflection uses uniqueness of the prefix address.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

structure Link (r : M.Star) (p : Iter M.W) : Prop where
  old : ∀ i, M.diag i ∈ p.supp ↔ i ∈ r.base.supp
  later : ∀ x (i : M.Later), i.val ∈ p.supp ↔ i ∈ (r.tail x).supp
  oldDom : ∀ i ν, (M.diag i,ν) ∈ p.dom ↔ (i,ν) ∈ r.base.dom
  laterDom : ∀ x (i : M.Later) ν, (i.val,ν) ∈ p.dom ↔ (i,ν) ∈ (r.tail x).dom
  output : ∀ x y, p.f (M.weave x y) = M.weave (r.base.f x) ((r.tail x).f y)
  oldPay : ∀ i ν x y, (p.pay (M.diag i) ν (M.weave x y)).val = M.diag (r.base.pay i ν x).val
  laterPay : ∀ (i : M.Later) ν x y, p.pay i.val ν (M.weave x y) = (r.tail x).pay i ν y

namespace Link
open Plan
variable {M} {r t : M.Star} {p q : Iter M.W}

theorem mono (u : M.Link r p) (v : M.Link t q) (l : r ≤ t) : p ≤ q := by
  have base := Family.base_mono l
  have tail := Family.tail_mono l
  refine ⟨fun j hj => ?_,fun ⟨j,ν⟩ hj => ?_,fun z => ?_⟩
  · rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (u.old i).mpr (Extends.supp base ((v.old i).mp hj))
    exact (u.later default i).mpr (Extends.supp (tail _) ((v.later _ i).mp hj))
  · rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (u.oldDom i ν).mpr (Extends.dom base ((v.oldDom i ν).mp hj))
    exact (u.laterDom default i ν).mpr (Extends.dom (tail _) ((v.laterDom _ i ν).mp hj))
  let x := M.pre z
  let y := M.post z
  have h : z = M.weave x y := (M.weave_parts _).symm
  refine ⟨M.weave (pull base x) (pull (tail x) y),?_,fun j ν hj => ?_⟩
  · rw [v.output,apply_pull,apply_pull,h,u.output]
  rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
  · apply Chip.ext
    rw [v.oldPay,pay_pull base _ _ _ ((v.oldDom _ _).mp hj),h,u.oldPay]
  rw [v.laterPay,pay_pull (tail x) _ _ _ ((v.laterDom _ _ _).mp hj),h,u.laterPay]

theorem base_le (u : M.Link r p) (v : M.Link t q) (l : p ≤ q) : r.base ≤ t.base := by
  refine ⟨fun i h => (u.old i).mp (Extends.supp l ((v.old i).mpr h)),
    fun ⟨i,ν⟩ h => (u.oldDom _ _).mp (Extends.dom l ((v.oldDom i ν).mpr h)),fun x => ?_⟩
  obtain ⟨z,e,h⟩ := Extends.branch l (M.weave x default)
  rw [← M.weave_parts z] at e h
  rw [v.output,u.output] at e
  refine ⟨M.pre z,by simpa only [pre_weave] using congrArg M.pre e,fun i ν a => ?_⟩
  have eq := congrArg Chip.val (h _ _ ((v.oldDom i ν).mpr a))
  rw [v.oldPay,u.oldPay] at eq
  exact Chip.ext (M.diag_inj eq)

theorem reflect (u : M.Link r p) (v : M.Link t q) (l : p ≤ q) : r ≤ t := by
  refine ⟨u.base_le v l,fun x => ?_⟩
  let x' := pull (u.base_le v l) x
  refine ⟨fun i h => (u.later x i).mp (Extends.supp l ((v.later x' i).mpr h)),
    fun ⟨i,ν⟩ h => (u.laterDom x i ν).mp (Extends.dom l ((v.laterDom x' i ν).mpr h)),
    fun y => ?_⟩
  obtain ⟨z,e,h⟩ := Extends.branch l (M.weave x y)
  rw [← M.weave_parts z] at e h
  rw [v.output,u.output] at e
  have eq : M.pre z = x' := t.base.chart.inj (by
    change t.base.f (M.pre z) = t.base.f (pull _ x)
    rw [apply_pull]
    simpa only [pre_weave] using congrArg M.pre e)
  refine ⟨M.post z,?_,fun i ν a => ?_⟩
  · rw [eq] at e
    simpa only [post_weave] using congrArg M.post e
  have slot := h _ _ ((v.laterDom x' i ν).mpr a)
  rwa [v.laterPay,u.laterPay,eq] at slot

theorem le_iff (u : M.Link r p) (v : M.Link t q) : r ≤ t ↔ p ≤ q :=
  ⟨u.mono v,u.reflect v⟩

end Link
end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
