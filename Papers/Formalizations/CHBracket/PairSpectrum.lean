import Formalizations.CHBracket.TwoSentence
import Formalizations.CHBracket.FunctionGraph

/-!
# Preservation of colours on every subset

For each subset A of the vertices, restrict the function to those
elements of the domain that are subsets of A. The resulting set of
labels agrees pointwise with the spectrum of the relation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Takes_d / takes_m (F E A n) in M using I :=
  ⟪∃ u ∈ E, u ⊆ A ∧ Formula.satisfies_orderedPairMem_iff(u,n,F)⟫

set_predicate Restricted_d / restricted_m (F E A a b) in M using I :=
  ⟪∀ u ∈ E, u ⊆ A → Formula.satisfies_orderedPairMem_iff(u,a,F) ∨
    Formula.satisfies_orderedPairMem_iff(u,b,F)⟫

set_predicate Spectrum_d / spectrum_m (d k c) in M using I :=
  ⟪∃ E, space_sat_l(E,c) ∧ ∃ F, Formula.satisfies_isFunctionFromTo_iff(F,E,d) ∧
    ∀ A, A ⊆ c → Formula.satisfies_equinumerous_iff(k,A) → ∀ n ∈ d, takes_sat_l(F,E,A,n)⟫

set_predicate TwoBound_d / twoBound_m (d k c E) in M using I :=
  ⟪(∃ e, e ∈ d) → ∀ F, Formula.satisfies_isFunctionFromTo_iff(F,E,d) →
    ∃ A, A ⊆ c ∧ Formula.satisfies_equinumerous_iff(k,A) ∧
      ∃ a ∈ d, ∃ b ∈ d, restricted_sat_l(F,E,A,a,b)⟫

variable {c d E F R A n a b : M.Domain}

theorem takes_iff (zf : M.Models ZF) (s : Space_d E c) (e : Matches I d E F R)
    (sub : M.MemberSubset A c) (hn : M.mem n d) :
    Takes_d I F E A n ↔ Hit_d I R A n := by
  constructor
  · rintro ⟨u,hu,h,g⟩
    obtain ⟨x,_,y,_,ne,p⟩ := (s u).mp hu
    obtain ⟨hx,hy⟩ := (sub_iff p).mp h
    exact ⟨x,hx,y,hy,ne,(e _ hu x y p n hn).mp g⟩
  rintro ⟨x,hx,y,hy,ne,g⟩
  obtain ⟨u,p⟩ := KP.exists_pair (ZF.modelsKP zf) x y
  have hu := (s u).mpr ⟨x,sub x hx,y,sub y hy,ne,p⟩
  exact ⟨u,hu,(sub_iff p).mpr ⟨hx,hy⟩,(e _ hu x y p n hn).mpr g⟩

theorem restricted_iff (zf : M.Models ZF) (s : Space_d E c) (e : Matches I d E F R)
    (sub : M.MemberSubset A c) (ha : M.mem a d) (hb : M.mem b d) :
    Restricted_d I F E A a b ↔ Covered_d I R A a b := by
  constructor
  · intro h x hx y hy ne
    obtain ⟨u,p⟩ := KP.exists_pair (ZF.modelsKP zf) x y
    have hu := (s u).mpr ⟨x,sub x hx,y,sub y hy,ne,p⟩
    exact (h u hu ((sub_iff p).mpr ⟨hx,hy⟩)).imp
      (e _ hu x y p _ ha).mp (e _ hu x y p _ hb).mp
  intro h u hu hs
  obtain ⟨x,_,y,_,ne,p⟩ := (s u).mp hu
  obtain ⟨hx,hy⟩ := (sub_iff p).mp hs
  exact (h x hx y hy ne).imp (e _ hu x y p _ ha).mpr (e _ hu x y p _ hb).mpr

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
