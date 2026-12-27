import Formalizations.MeetingMADNegativeInner.PersistentActors
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Filter.Extension

/-! Exact finite cardinal arithmetic and cofinality needed for the model-internal
selective finite-arity Ramsey argument. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w U X : M.Domain}

theoremₛ finite_ordinal_rep (hw : M.IsOmega w) (fin : Finite_d pairs w X) :
    ∃ n, M.mem n w ∧ M.Equinumerous pairs n X := by
  obtain_dep ⟨n,card,eq⟩ := ZFC.cardinal_rep_l pairs Z X
  rcases KP.ordinal_trichotomy_l kp card.1 (hw.isOrdinal kp) with same | lt | gt
  · subst n
    obtain_dep ⟨g,hg⟩ := eq
    exact (not_finite_of_omega_injection Z hw ⟨g,hg.1⟩ fin).elim
  · exact ⟨n,lt,eq⟩
  · obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs (card.1.transitive w gt)
    obtain_dep ⟨g,hg⟩ := eq
    obtain_dep ⟨h,hh⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
    exact (not_finite_of_omega_injection Z hw ⟨h,hh⟩ fin).elim

/-- Deleting one point from a set of cardinality the successor of n
gives a set of cardinality exactly n, including nonstandard finite n. -/
theoremₛ erase_successor_size (hw : M.IsOmega w)
    {n s P Q x : M.Domain} (hn : M.mem n w) (hs : M.SuccessorOf s n)
    (hsw : M.mem s w) (size : M.Equinumerous pairs s P) (hx : M.mem x P)
    (erase : ∀ y, M.mem y Q ↔ M.mem y P ∧ y ≠ x) :
    M.Equinumerous pairs n Q := by
  obtain_dep ⟨f,hf⟩ := size.symm zf pairs
  have small := ZF.delete_bound_l pairs zf hs ⟨f,hf.1⟩ hx erase
  obtain_dep ⟨k,hk,eq⟩ := finite_ordinal_rep Z hw ⟨n,hn,small⟩
  have ord := hw.isOrdinal kp
  rcases ord.compare_eq_l Z.1 hk hn with same | kn | nk
  · exact same ▸ eq
  · obtain_dep ⟨t,tk,ht⟩ := hw.1.2 k hk
    obtain_dep ⟨g,hg⟩ := eq.symm zf pairs
    have ins : ∀ y, M.mem y P ↔ M.mem y Q ∨ y=x := by
      intro y
      constructor
      · intro hy
        by_cases e : y=x
        · exact Or.inr e
        · exact Or.inl ((erase y).mpr ⟨hy,e⟩)
      · rintro (hy | rfl)
        · exact ((erase y).mp hy).1
        · exact hx
    have p_t := ZF.insert_bound_l pairs zf tk ⟨g,hg.1⟩ ins
    have sub : M.MemberSubset t n := by
      intro y hy
      rcases (tk y).mp hy with yk | same
      · exact (ord.mem hn).transitive k kn y yk
      · exact (Z.1.eq_of_same_members y k same).symm ▸ kn
    obtain_dep ⟨a,ha⟩ := size
    obtain_dep ⟨b,hb⟩ := p_t
    obtain_dep ⟨c,hc⟩ := ZF.exists_compositionInjection zf pairs ha.1 hb
    obtain_dep ⟨d,hd⟩ := ZF.exists_inclusionInjection zf pairs sub
    obtain_dep ⟨e,he⟩ := ZF.exists_compositionInjection zf pairs hc hd
    exact (ZF.finite_ordinal_not_le_l pairs zf hw s hsw n hs.predecessor_mem ⟨e,he⟩).elim
  · obtain_dep ⟨a,ha⟩ := eq
    obtain_dep ⟨b,hb⟩ := small
    obtain_dep ⟨c,hc⟩ := ZF.exists_compositionInjection zf pairs ha.1 hb
    exact (ZF.finite_ordinal_not_le_l pairs zf hw k hk n nk ⟨c,hc⟩).elim

/-- Every member of a model-internal free ultrafilter is cofinal in its
natural numbers. This only uses actual finite-subset arithmetic. -/
theoremₛ free_member_cofinal (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    {V m} (hv : M.mem V U) (hm : M.mem m w) :
    ∃ x, M.mem x V ∧ M.mem m x := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨s,sm,hs⟩ := hw.1.2 m hm
  have ord := hw.isOrdinal kp
  have sub : M.MemberSubset V s := by
    intro x hx
    rcases ord.compare_eq_l Z.1 (uf.1.1 V hv x hx) hm with e | xm | mx
    · exact e.symm ▸ sm.predecessor_mem
    · exact (ord.mem hs).transitive m sm.predecessor_mem x xm
    · exact (no ⟨x,hx,mx⟩).elim
  exact free V hv ⟨s,hs,ZF.exists_inclusionInjection zf pairs sub⟩

#print axioms finite_ordinal_rep
#print axioms erase_successor_size
#print axioms free_member_cofinal
end Formalizations.MeetingMADNegativeInner
