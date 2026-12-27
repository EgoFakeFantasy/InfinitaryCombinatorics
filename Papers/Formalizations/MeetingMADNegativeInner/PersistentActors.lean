import Formalizations.MeetingMADNegativeInner.ClippedTower
import SplittingNumbers
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-!
# Infinitely many model-internal persistent actors

For a countable descending-mod-finite family of positive reals there
are internally infinitely many old actors meeting every member.
Removing a purported finite persistent support and using a genuine
internal infinite pseudointersection would violate MAD maximality.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w X A L H : M.Domain}

theoremₛ not_finite_of_omega_injection (hw : M.IsOmega w)
    (big : M.CardinalLessOrEqual pairs w X) :
    ¬ Finite_d pairs w X := by
  intro fin
  obtain_dep ⟨n,hn,small⟩ := fin
  obtain_dep ⟨s,sn,hs⟩ := hw.1.2 n hn
  obtain_dep ⟨f,inj⟩ := big
  obtain_dep ⟨g,inj'⟩ := small
  obtain_dep ⟨h,comp⟩ := ZF.exists_compositionInjection zf pairs inj inj'
  obtain_dep ⟨j,inc⟩ := ZF.exists_inclusionInjection zf pairs ((hw.isOrdinal kp).transitive.memberSubset hs)
  obtain_dep ⟨r,rr⟩ := ZF.exists_compositionInjection zf pairs inc comp
  exact ZF.finite_ordinal_not_le_l pairs zf hw s hs n sn.predecessor_mem ⟨r,rr⟩

theoremₛ omega_injection_of_not_finite (hw : M.IsOmega w)
    (big : ¬ Finite_d pairs w X) : M.CardinalLessOrEqual pairs w X := by
  obtain_dep ⟨κ,ck,eq⟩ := ZFC.cardinal_rep_l pairs Z X
  have sub : M.MemberSubset w κ := by
    rcases KP.ordinal_trichotomy_l kp (hw.isOrdinal kp) ck.1 with rfl | h | h
    · exact fun _ hx => hx
    · exact ck.1.transitive w h
    · obtain_dep ⟨g,gb⟩ := eq.symm zf pairs
      exact (big ⟨κ,h,g,gb.1⟩).elim
  obtain_dep ⟨f,inj⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g,gb⟩ := eq
  exact ZF.exists_compositionInjection zf pairs inj gb.1

variable (M : Structure.{u}) in
set_predicate Persistent_d / persistent_m (w A L H) in M :=
  ⟪∀ a, a ∈ H ↔ a ∈ A ∧ ∀ Y ∈ L, meetsInf_sat_l(w,Y,a)⟫

theoremₛ persistent_support_infinite (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A) (size : M.CardinalLessOrEqual pairs L w)
    (positive : ∀ Y, M.mem Y L → Positive_d pairs w A Y)
    (linear : ∀ Y, M.mem Y L → ∀ V, M.mem V L →
      TailSub_d M w Y V ∨ TailSub_d M w V Y) :
    ∃ H, Persistent_d M w A L H ∧ M.CardinalLessOrEqual pairs w H := by
  obtainₛ H,law := ⟪a ∈ A | ∀ Y ∈ L, meetsInf_sat_l(w,Y,a)⟫
  have hp : Persistent_d M w A L H := law
  refine ⟨H,hp,omega_injection_of_not_finite Z hw ?_⟩
  intro fin
  by_cases hL : ∃ Y, M.mem Y L
  · obtainₛ D,cut := ⟪m ∈ w | ∀ a ∈ H, ¬ m ∈ a⟫
    have hmeet Y (hy : M.mem Y L) : MeetsInf_d M w Y D := by
      intro i hi
      apply Classical.byContradiction
      intro no
      apply (positive Y hy).2
      refine ⟨(positive Y hy).1,H,fun a ha => ((law a).mp ha).1,fin,i,hi,?_⟩
      intro m my im
      apply Classical.byContradiction
      intro bad
      have md : M.mem m D := (cut m).mpr ⟨(positive Y hy).1 m my,
        fun a ha ma => bad ⟨a,ha,ma⟩⟩
      exact no ⟨m,my,md,im⟩
    obtain_dep ⟨B,big,bd,tail⟩ := clipped_tower Z hw size hL
      (fun Y hy => (positive Y hy).1) linear hmeet
    obtain_dep ⟨a,ha,hit⟩ := fam.2.2.2 B big
    have persist : ∀ Y, M.mem Y L → MeetsInf_d M w Y a := by
      intro Y hy i hi
      obtain_dep ⟨t,ht,fit⟩ := tail Y hy
      obtain_dep ⟨j,hj,ij,tj⟩ := above_two Z hw hi ht
      obtain_dep ⟨m,mb,ma,jm⟩ := hit j hj
      have tr := ((hw.isOrdinal kp).mem (big.1 m mb)).transitive j jm
      exact ⟨m,fit m mb (tr t tj),ma,tr i ij⟩
    have ah := (law a).mpr ⟨ha,persist⟩
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨m,mb,ma,_⟩ := hit o ho
    exact ((cut m).mp (bd m mb)).2 a ah ma
  have eq : H=A := Z.1.eq_of_same_members H A (fun a =>
    ⟨fun h => ((law a).mp h).1,fun h => (law a).mpr ⟨h,fun Y hy => (hL ⟨Y,hy⟩).elim⟩⟩)
  exact not_finite_of_omega_injection Z hw fam.1 (eq ▸ fin)

#print axioms omega_injection_of_not_finite
#print axioms persistent_support_infinite
end Formalizations.MeetingMADNegativeInner
