import Formalizations.CHBracket.ObjectNegative
import Formalizations.CHBracket.ProductColors

/-!
# Computing the second uncountable cardinal in the product model

The first projection enumerates every set of size at most the old
continuum. Combined with the preservation bounds this gives the exact
successor required by the set-theoretic sentences.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ProductModel
open Easton

abbrev B := Easton.Algebra
def vertices : Easton.V → Name B := predecessors κ₀.ord
def relation := table vertices paint

theorem smaller (U : Point B) {I : Type} (g : I → Name B) (s : #I < κ₀) :
    U.model.CardinalLessOrEqual U.pairs (U.proj (family g))
      (U.proj (ordName (ℵ₁ : Cardinal).ord)) := by
  obtain ⟨e⟩ := (show #I ≤ #RealBits from (Order.lt_succ_iff.mp s).trans_eq size_bits.symm)
  let G := Function.extend e g (fun _ => naturals)
  let v := along (left Q) slot
  let f (ν : OmegaOne) := Name.mix G (v ν)
  have inc : U.model.MemberSubset (U.proj (family g)) (U.proj (family f)) := by
    have r := Reads.allOf g (p := fun x => Name.mem x (family f))
      (R := fun W x => W.model.mem x (W.proj (family f))) (fun _ => Reads.mem _ _)
    apply (r U).mp
    refine U.mono U.top (le_iInf fun i => ?_)
    rw [mem_family]
    refine (collapse_onto (e i)).ge.trans (iSup_mono fun ν => ?_)
    have eq : G (e i) = g i := e.injective.extend_apply _ _ i
    rw [← eq]
    exact Name.mix_eq G _ (collapse_name.2 ν) (e i)
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,sub⟩ := ZF.exists_inclusionInjection zf U.pairs inc
  obtain ⟨_,inj⟩ := U.family_le f size_one.le
  exact ZF.exists_compositionInjection zf U.pairs sub inj

theorem next : NextValue B κ₀ := by
  intro U init
  refine ⟨init,U.ord_mem (ord_lt_ord.mpr Easton.big),?_⟩
  apply U.all_smaller (p := fun a => value (args a (ordName (ℵ₁ : Cardinal).ord))
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)))
    (R := fun W a => W.model.CardinalLessOrEqual W.pairs a
      (W.proj (ordName (ℵ₁ : Cardinal).ord)))
  · intro a W
    rw [← W.truth,Formula.satisfies_cardinalLessOrEqual_iff W.pairs W.extensional]
    rfl
  · exact fun W _ g size => smaller W g size

end ProductModel

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
