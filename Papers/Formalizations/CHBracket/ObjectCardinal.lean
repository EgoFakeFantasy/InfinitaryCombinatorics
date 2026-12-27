import Formalizations.CHBracket.ObjectNegative
import Formalizations.CHBracket.Collapse

/-!
# Cardinal calculation for the measurable construction in YesMetaZFC

Every smaller internal ordinal embeds into the first uncountable
ordinal. The same iteration preserves κ and computes the continuum
exactly. No continuum hypothesis is needed in the ground universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical
variable {κ : Cardinal.{0}} [OrderBot (Stage κ)] (M : Hull κ)
include M

theorem iteration_continuum [HasHulls κ] : LongContinuumValue (B κ) κ := by
  refine ⟨fun _ h _ hv => no_countable_enum hv h,
    fun _ _ l k _ hv => M.chain.noCollapse M.regular l k hv,
    ⟨realRow (@Chip (Stage κ) _),realRow_name _,realRow_distinct _⟩,
    {v | PartitionName v},?_,fun _ h => h,?_⟩
  · exact (mk_subtype_le _).trans (M.function_size (mk_nat.trans_lt M.unc)
      (M.function_size (mk_nat.trans_lt M.unc) M.algebra_size))
  intro v hv
  refine top_unique (le_iSup_of_le v (le_iSup_of_le hv (le_iInf fun n =>
    le_iInf fun a => le_iInf fun b => le_iInf fun ne => ?_)))
  rw [hv.2 n a b ne,compl_bot]

theorem small_cardinal (V : Point (B κ)) {I : Type} (g : I → Name (B κ)) (s : #I < κ) :
    V.model.CardinalLessOrEqual V.pairs (V.proj (family g))
      (V.proj (ordName (ℵ₁ : Cardinal).ord)) := by
  cases isEmpty_or_nonempty I with
  | inl empty => exact V.family_le g (by simp)
  | inr nonempty =>
    obtain ⟨v,hv,full⟩ := M.often s
    let f (ν : OmegaOne) := Name.mix g (v ν)
    have inc : V.model.MemberSubset (V.proj (family g)) (V.proj (family f)) := by
      have r := Reads.allOf g (p := fun x => Name.mem x (family f))
        (R := fun U x => U.model.mem x (U.proj (family f))) (fun _ => Reads.mem _ _)
      apply (r V).mp
      refine V.mono V.top (le_iInf fun i => ?_)
      rw [mem_family]
      refine (full i ∅ Set.countable_empty).ge.trans (iSup_mono fun ν =>
        iSup_le fun _ => ?_)
      exact Name.mix_eq g _ (hv.2 ν) i
    have zf := ZFC.models_zf_l V.models_zfc
    obtain ⟨_,sub⟩ := ZF.exists_inclusionInjection zf V.pairs inc
    obtain ⟨_,inj⟩ := V.family_le f size_one.le
    exact ZF.exists_compositionInjection zf V.pairs sub inj

theorem iteration_next : NextValue (B κ) κ := by
  intro U init
  refine ⟨init,U.ord_mem (ord_lt_ord.mpr M.large),?_⟩
  apply U.all_smaller (p := fun a => value (args a (ordName (ℵ₁ : Cardinal).ord))
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)))
    (R := fun V a => V.model.CardinalLessOrEqual V.pairs a
      (V.proj (ordName (ℵ₁ : Cardinal).ord)))
  · intro a V
    rw [← V.truth,Formula.satisfies_cardinalLessOrEqual_iff V.pairs V.extensional]
    rfl
  · exact fun V _ g size => small_cardinal M V g size

theorem iteration_consistent_of_bracket [HasHulls κ] (h : BooleanBracket (Stage κ) (B κ)) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert missing ZFC) :=
  missing_consistent M.large (iteration_continuum M) (iteration_next M) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
