import Formalizations.CHBracket.MeasuredRelations

/-!
# Inaccessibility from local measures with graph parameters

A short cofinal sequence would put an unbounded family of final
segments in one table. An injection into a small power set would
provide a table whose columns must repeat.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace MeasuredGraphs
variable (m : MeasuredGraphs κ) (u : ℵ₀ < κ)
include m u

theorem regular : κ.IsRegular := by
  refine ⟨u.le,le_of_not_gt fun lt => ?_⟩
  obtain ⟨s,co,d⟩ := Order.exists_cof_eq (Stage κ)
  have size : #s = κ.ord.cof := d.trans (Ordinal.cof_toType _)
  obtain ⟨k,⟨b⟩⟩ := Hull.enumeration (size.trans_lt lt)
  let p (i j : Stage κ) := ∀ h : i < k, (b ⟨i,h⟩).val < j
  obtain ⟨C,R,r,e⟩ := relation m u p
  obtain ⟨j,h⟩ := (C.before r e k fun i hi =>
    (C.high (b ⟨i,hi⟩).val).mono fun _ w _ => w).exists
  obtain ⟨x,hx,l⟩ := co j
  obtain ⟨i,eq⟩ := b.surjective ⟨x,hx⟩
  have bad : (b i).val < j := h i.val i.property i.property
  rw [eq] at bad
  exact bad.not_ge l

theorem limit : κ.IsStrongLimit := by
  refine ⟨(aleph0_pos.trans u).ne',fun {c} hc => lt_of_not_ge fun le => ?_⟩
  have emb : #(Stage κ) ≤ #(Set (Stage c)) := by
    simp only [Stage,mk_set,mk_ord_toType]
    exact le
  obtain ⟨f⟩ := emb
  obtain ⟨k,⟨b⟩⟩ := Hull.enumeration ((mk_ord_toType c).trans_lt hc)
  let p (i j : Stage κ) := ∀ h : i < k, b ⟨i,h⟩ ∈ f j
  obtain ⟨C,R,r,e⟩ := relation m u p
  obtain ⟨T,many⟩ := C.stabilized r k
  obtain ⟨i,hi⟩ := many.exists
  obtain ⟨j,hj,ne⟩ := (many.and (C.free i)).exists
  apply ne
  apply f.injective
  ext z
  obtain ⟨a,rfl⟩ := b.surjective z
  have one (y) : b a ∈ f y ↔ rowOf R a.val y :=
    (show b a ∈ f y ↔ p a.val y from ⟨fun v _ => v,fun v => v a.property⟩).trans (e _ _).symm
  exact (one j).trans ((hj _ a.property).trans ((hi _ a.property).symm.trans (one i).symm))

theorem inaccessible : κ.IsInaccessible :=
  isInaccessible_def.mpr ⟨u,regular m u,limit m u⟩

theorem hulls : HasHulls κ :=
  MeasuredGraphs.hasHulls m (inaccessible m u)

end MeasuredGraphs

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
