import InfinitaryCombinatorics.Forcing.ChainCondition
import InfinitaryCombinatorics.InnerModel.Presentations
import YesMetaZFC.Model.Forcing.CCC.Basic

/-! # The native preorder as an internal forcing order

All conditions of P are positive. In the internal order the excluded
value is the carrier itself, which is never a member of itself.
Compatibility and the countable chain condition are equivalent in
both directions for any presentation of P.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open YesMetaZFC.Model.Forcing.Internal
variable {P : Type u} [Preorder P] {B : V.{u}.Domain} (a : Presents P B)

def relation : V.{u}.Domain :=
  graph (fun e : {q : P × P // q.1 ≤ q.2} => a.code e.val.1)
    (fun e => a.code e.val.2)

theorem relation_read (x y : V.{u}.Domain) :
    Entry_d V x y (relation a) ↔
    ∃ e : {q : P × P // q.1 ≤ q.2}, x = a.code e.val.1 ∧ y = a.code e.val.2 :=
  entry (fun e : {q : P × P // q.1 ≤ q.2} => a.code e.val.1) (fun e => a.code e.val.2) x y

theorem relation_iff (p q : P) :
    Entry_d V (a.code p) (a.code q) (relation a) ↔ p ≤ q := by
  rw [relation_read]
  constructor
  · rintro ⟨e,x,y⟩
    rw [a.inj x,a.inj y]
    exact e.property
  exact fun h => ⟨⟨(p,q),h⟩,rfl,rfl⟩

omit [Preorder P] in
theorem positive (p : P) : a.code p ≠ B := by
  intro e
  have m := a.point p
  rw [e] at m
  exact KP.mem_irrefl_d (ZF.modelsKP zf) B m

theorem order : Cond_order_d V B (relation a) B := by
  constructor
  · intro x m
    obtain ⟨p,rfl⟩ := (a.mem x).mp m
    exact (relation_iff a p p).mpr le_rfl
  · intro x y z mx my mz h g
    obtain ⟨p,rfl⟩ := (a.mem x).mp mx
    obtain ⟨q,rfl⟩ := (a.mem y).mp my
    obtain ⟨r,rfl⟩ := (a.mem z).mp mz
    exact (relation_iff a p r).mpr (((relation_iff a p q).mp h).trans ((relation_iff a q r).mp g))
  intro x _ h
  obtain ⟨e,_,eq⟩ := (relation_read a _ _).mp h
  exact (positive a e.val.2 eq.symm).elim

theorem compatible_iff (p q : P) :
    Cmp_d V B (relation a) B (a.code p) (a.code q) ↔
      InfinitaryCombinatorics.Forcing.Compatible p q := by
  constructor
  · rintro ⟨x,⟨m,_,xp⟩,xq⟩
    obtain ⟨r,rfl⟩ := (a.mem x).mp m
    exact ⟨r,(relation_iff a r p).mp xp,(relation_iff a r q).mp xq⟩
  rintro ⟨r,rp,rq⟩
  exact ⟨a.code r,⟨a.point r,positive a r,(relation_iff a r p).mpr rp⟩,
    (relation_iff a r q).mpr rq⟩

theorem ccc_iff :
    Ccc_d V (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) B (relation a) B ↔
      InfinitaryCombinatorics.Forcing.CCC P := by
  constructor
  · intro h A anti
    let f : A → V.{u}.Domain := fun p => a.code p.val
    let T := collect f
    let t : Presents A T := ⟨f,a.inj.comp Subtype.val_injective,mem_collect f⟩
    refine le_aleph0_iff_set_countable.mp ((t.bound_iff ℵ₀).mp (h T ?_))
    constructor
    · intro x m
      obtain ⟨p,rfl⟩ := (t.mem x).mp m
      exact ⟨a.point p.val,positive a p.val⟩
    intro x y mx my cmp
    obtain ⟨p,rfl⟩ := (t.mem x).mp mx
    obtain ⟨q,rfl⟩ := (t.mem y).mp my
    exact congrArg a.code (Classical.byContradiction fun ne =>
      anti p.property q.property ne ((compatible_iff a _ _).mp cmp))
  intro h T anti
  let A := {p : P | V.mem (a.code p) T}
  have small : A.Countable := by
    apply h
    intro p hp q hq ne cmp
    exact ne (a.inj (anti.2 _ _ hp hq ((compatible_iff a p q).mpr cmp)))
  have all (x : V.{u}.Domain) : V.mem x T ↔ ∃ p : A, x = a.code p.val := by
    constructor
    · intro m
      obtain ⟨p,rfl⟩ := (a.mem x).mp (anti.1 x m).1
      exact ⟨⟨p,m⟩,rfl⟩
    rintro ⟨p,rfl⟩
    exact p.property
  let t : Presents A T := ⟨fun p => a.code p.val,a.inj.comp Subtype.val_injective,all⟩
  exact (t.bound_iff ℵ₀).mpr (le_aleph0_iff_set_countable.mpr small)

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
