import YesMetaZFC.Model.Forcing.Order.GlobalDense
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.Model.Forcing.Extension.Generic
import Formalizations.CHBracket.CountablePosets

/-!
# Reading a set poset in the language of internal forcing

Haoxuan Ye

The positive cone itself is the carrier. The carrier is not a member of
itself, so it also serves as the formal zero outside the poset.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {G N : TransitiveModel}


theorem descend {a b : 𝕍} (h : a ∈ G.V) (m : b ∈ a) : b ∈ G.V :=
  G.trans _ h m

theorem coords {p x y : 𝕍} (m : p ∈ G.V) (e : ZFSet.pair x y ∈ p) : x ∈ G.V ∧ y ∈ G.V := by
  have a := descend (G := G) (descend m e) (ZFSet.mem_pair.mpr (.inr rfl))
  exact ⟨descend a (ZFSet.mem_pair.mpr (.inl rfl)),descend a (ZFSet.mem_pair.mpr (.inr rfl))⟩

theorem ground_pair (p x y : G.model.Domain) :
    Pair_d G.model p x y ↔ p.val = ({x.val,y.val} : 𝕍) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro m
      exact ((h ⟨_,descend p.property m⟩).mp m).imp (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact (h x).mpr (.inl rfl)
    · exact (h y).mpr (.inr rfl)
  intro h z
  change z.val ∈ p.val ↔ _
  rw [h,ZFSet.mem_pair]
  exact or_congr Subtype.val_inj Subtype.val_inj

theorem ground_kpair (p x y : G.model.Domain) :
    KPair_d G.model p x y ↔ p.val = ZFSet.pair x.val y.val := by
  constructor
  · rintro ⟨s,t,h,i,j⟩
    have a : Pair_d G.model s x x := fun z => (h z).trans or_self_iff.symm
    rw [(ground_pair _ _ _).mp j,(ground_pair _ _ _).mp i,(ground_pair _ _ _).mp a,
      ZFSet.pair_eq_singleton]
    rfl
  intro h
  have k : ZFSet.pair x.val y.val ∈ G.V := h ▸ p.property
  let s : G.model.Domain := ⟨{x.val},descend k (ZFSet.mem_pair.mpr (.inl rfl))⟩
  let t : G.model.Domain := ⟨{x.val,y.val},descend k (ZFSet.mem_pair.mpr (.inr rfl))⟩
  refine ⟨s,t,fun z => ?_,(ground_pair _ _ _).mpr rfl,(ground_pair _ _ _).mpr h⟩
  exact ZFSet.mem_singleton.trans Subtype.val_inj

theorem ground_entry (x y p : G.model.Domain) :
    Entry_d G.model x y p ↔ ZFSet.pair x.val y.val ∈ p.val := by
  constructor
  · rintro ⟨z,k,m⟩
    rw [← (ground_kpair _ _ _).mp k]
    exact m
  intro k
  exact ⟨⟨_,descend p.property k⟩,(ground_kpair _ _ _).mpr rfl,k⟩

namespace Poset

variable (Q : Poset G)

abbrev carrier : G.model.Domain := ⟨Q.P,Q.internal.1⟩
abbrev relation : G.model.Domain := ⟨Q.R,Q.internal.2⟩
abbrev holds (G : TransitiveModel) (g : 𝕍) (x : G.model.Domain) := x.val ∈ g

theorem nz (x : G.model.Domain) (hx : G.model.mem x Q.carrier) : x ≠ Q.carrier := by
  rintro rfl
  exact ZFSet.mem_irrefl _ hx

theorem order : Cond_order_d G.model Q.carrier Q.relation Q.carrier := by
  refine ⟨fun x m => (ground_entry _ _ _).mpr (Q.refl _ m),?_,?_⟩
  · intro x y z _ _ _ h t
    exact (ground_entry _ _ _).mpr (Q.trans _ _ _
      ((ground_entry _ _ _).mp h) ((ground_entry _ _ _).mp t))
  intro x _ h
  obtain ⟨_,_,_,k,e⟩ := Q.pairs _ ((ground_entry _ _ _).mp h)
  have j : Q.P = _ := (ZFSet.pair_inj.mp e).2
  rw [← j] at k
  exact False.elim (ZFSet.mem_irrefl Q.P k)

end Poset
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
