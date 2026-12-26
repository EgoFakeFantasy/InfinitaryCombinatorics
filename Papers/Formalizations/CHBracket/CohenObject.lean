import Formalizations.CHBracket.ObjectColor
import Formalizations.CHBracket.Cohen

/-!
# The all-colours side as a YesMetaZFC consistency theorem

At an arbitrary Boolean point one colour can be a mixture of infinitely
many ground colours. The union of all exceptional countable supports
is still countable. This rules out every missing internal colour.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace CohenModel
open CohenEdges

abbrev algebra := B OmegaTwo
abbrev length := Order.succ (ℵ₁ : Cardinal.{0})
def vertices : OmegaTwo → Name algebra := predecessors length.ord
def relation : Name algebra := table vertices paint

theorem continuum (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : LongContinuumValue algebra length := by
  obtain ⟨cc,distinct,upper⟩ := cohen_continuum ch
  refine ⟨fun _ lt _ hv =>
    cc.noCollapse isRegular_aleph_one (aleph_one_le_iff.mpr lt) (mk_nat.trans_lt lt) hv,
    fun _ _ le lt _ hv => cc.noCollapse isRegular_aleph_one ((Order.lt_succ _).le.trans le) lt hv,
    ⟨fun i : OmegaTwo => Cohen.row (i,i),fun _ => Cohen.row_name _,?_⟩,
    {v | PartitionName v},upper,fun _ h => h,?_⟩
  · exact fun i j l => distinct (j,j) (i,i) (fun e => l.ne (congrArg Prod.fst e.symm))
  intro v hv
  refine top_unique (le_iSup_of_le v (le_iSup_of_le hv (le_iInf fun n =>
    le_iInf fun a => le_iInf fun b => le_iInf fun ne => ?_)))
  rw [hv.2 n a b ne,compl_bot]

theorem support (A : Name algebra) (i : OmegaTwo)
    (e : (⨅ k, occurrence relation A (num k))ᶜ ⊓ Name.mem (vertices i) A ≠ ⊥) :
    ∃ k, Name.mem (vertices i) A ⊓ (hit (fun j => Name.mem (vertices j) A) k)ᶜ ≠ ⊥ := by
  by_contra! bad
  apply e
  apply bot_unique
  rw [inf_comm]
  apply disjoint_iff_inf_le.mp
  rw [← le_compl_iff_disjoint_right,compl_compl]
  refine le_iInf fun k => le_trans (b := hit (fun j => Name.mem (vertices j) A) k) ?_ ?_
  · simpa using le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr (bad k).le)
  exact iSup_le fun a => iSup_le fun b => iSup_le fun ne =>
    hit_le (separated_ord _) paint A k a b ne

theorem rainbow (U : Point algebra) :
    Rainbow_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (ordName length.ord)) := by
  rw [ord_family length.ord]
  refine ⟨U.proj relation,paints (separated_ord _) paint (fun _ _ => Cohen.total _)
    symmetric (fun _ _ => Cohen.exclusive _) U,?_⟩
  intro X sub eq
  obtain ⟨A,rfl⟩ := U.onto X
  apply (all_hits relation A U).mp
  by_contra bad
  let S (k : ℕ) := {i | Name.mem (vertices i) A ⊓ (hit (fun j => Name.mem (vertices j) A) k)ᶜ ≠ ⊥}
  have small : (⋃ k, S k).Countable := Set.countable_iUnion fun _ => miss_countable _ _
  obtain ⟨_,count⟩ := in_countable U vertices A sub _ small _ ((U.compl _).mpr bad)
    (fun i h => Set.mem_iUnion.mpr (support A i h))
  obtain ⟨_,bij⟩ := eq
  exact (U.first_of_ccc (Cohen.ccc _)).2.1
    (ZF.exists_compositionInjection (ZFC.models_zf_l U.models_zfc) U.pairs bij.1 count)

theorem truth (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : sentence algebra allColors = ⊤ := by
  have cont := continuum ch
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have card := U.long_continuum (aleph0_lt_aleph_one.trans (Order.lt_succ _)) cont hp
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (existsStrong_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,⟨U.omega_name,U.first_of_no_enum cont.1,U.next_card card.1,hp,card⟩,rainbow U⟩

/-- In the pure language of membership, ZFC plus continuum ℵ₂ plus
one full-spectrum colouring on all internal sets of size ℵ₁. -/
theorem consistent (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert allColors ZFC) :=
  zfc_consistent_insert ((truth ch).trans_ne top_ne_bot)

end CohenModel

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
