import Formalizations.CHBracket.InitialSet
import Formalizations.CHBracket.StrongSource
import Formalizations.CHBracket.WorldSentence

/-!
# Coding functions and arbitrary ordinal-length sequences

The graph condition excludes entries outside the domain and stray
non-pairs. This matters for sequences whose membership in U is tested.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

section
variable (M : Structure.{1})

set_predicate Sequence_d / sequence_m (I R) in M :=
  ⟪(∀ t ∈ R, ∃ x ∈ I, ∃ y, kpair_sat_l(t,x,y)) ∧
    ∀ x ∈ I, ∃ y, link_sat_l(R,x,y) ∧
      ∀ z, link_sat_l(R,x,z) → Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

set_predicate Into_d / into_m (I R U) in M :=
  ⟪∀ x ∈ I, ∀ y, link_sat_l(R,x,y) → y ∈ U⟫

set_predicate Short_d / short_m (U k) in M :=
  ⟪∀ a ∈ k, ∀ R, sequence_sat_l(a,R) → into_sat_l(a,R,U) → R ∈ U⟫

set_predicate Source_d / source_m (U k) in M :=
  ⟪model_sat_l(U) ∧ orders_sat_l(U) ∧ sameSize_sat_l(U,k) ∧ k ∈ U ∧ short_sat_l(U,k)⟫

end

structure Listing (I : Type) (a : Z) where
  f : I → Z
  inj : Function.Injective f
  mem : ∀ x, x ∈ a ↔ ∃ i, f i = x

namespace Listing
variable {I : Type} {a R : Z} (l : Listing I a)

def code (g : I → Z) := ZFSet.range fun i => ZFSet.pair (l.f i) (g i)

theorem edge (g : I → Z) (i : I) (y : Z) :
    Link_d sets (l.code g) (l.f i) y ↔ g i = y := by
  rw [link_iff,code,ZFSet.mem_range]
  simp only [ZFSet.pair_inj,l.inj.eq_iff,exists_eq_left]

theorem here (i : I) : l.f i ∈ a := (l.mem _).mpr ⟨_,rfl⟩

theorem reads (g : I → Z) : Sequence_d sets a (l.code g) := by
  constructor
  · intro t k
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp k
    exact ⟨_,l.here i,_,(kpair_iff _ _ _).mpr rfl⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (l.mem _).mp hx
  exact ⟨_,(l.edge g i _).mpr rfl,fun z h => (l.edge g i z).mp h⟩

include l in
theorem recover (h : Sequence_d sets a R) : ∃ g : I → Z, l.code g = R := by
  choose g k m using fun i => h.2 _ (l.here i)
  refine ⟨g,ZFSet.ext fun t => ?_⟩
  rw [code,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (link_iff _ _ _).mp (k i)
  intro ht
  obtain ⟨x,hx,y,u⟩ := h.1 _ ht
  obtain ⟨i,rfl⟩ := (l.mem _).mp hx
  obtain rfl := (kpair_iff _ _ _).mp u
  exact ⟨i,congrArg (ZFSet.pair _) (m i y ((link_iff _ _ _).mpr ht))⟩

theorem into (g : I → Z) (U : Z) : Into_d sets a (l.code g) U ↔ ∀ i, g i ∈ U := by
  refine ⟨fun h i => h _ (l.here i) _ ((l.edge g i _).mpr rfl),?_⟩
  intro h x hx y p
  obtain ⟨i,rfl⟩ := (l.mem _).mp hx
  exact (l.edge _ _ _).mp p ▸ h i

end Listing

variable {κ : Cardinal.{0}}

def full (κ : Cardinal.{0}) : Listing (Stage κ) (K κ) :=
  ⟨idx,idx_inj,fun _ => entries⟩

def segment (i : Stage κ) : Listing (Iio i) (idx i) :=
  ⟨fun x => idx x.val,idx_inj.comp Subtype.val_injective,fun _ => below⟩

theorem short_iff (W : World) :
    Short_d sets W.U (K κ) ↔ ClosedBelow κ W := by
  constructor
  · intro h i f v
    exact h _ (entry i) _ ((segment i).reads f) (((segment i).into f _).mpr v)
  intro h a t R s p
  obtain ⟨i,rfl⟩ := entries.mp t
  obtain ⟨f,rfl⟩ := (segment i).recover s
  exact h i f (((segment i).into f _).mp p)

theorem source_iff (U : Z) : Source_d sets U (K κ) ↔ ∃ M : KModel κ, M.W.U = U := by
  have k : (K κ).card = κ := (Ordinal.card_toZFSet _).trans (card_ord _)
  constructor
  · rintro ⟨q,o,b,a,t⟩
    obtain ⟨W,rfl⟩ := (model_iff _).mp q
    exact ⟨⟨W,(orders_iff _).mp o,((size_iff _ _).mp b).trans k,a,(short_iff _).mp t⟩,rfl⟩
  rintro ⟨M,rfl⟩
  exact ⟨model_of_world _,(orders_iff _).mpr M.wellorders,(size_iff _ _).mpr
    (M.size.trans k.symm),M.base,(short_iff _).mpr M.closed⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
