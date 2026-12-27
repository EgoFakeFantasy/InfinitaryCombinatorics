import Formalizations.MeetingMADNegativeInner.SelectiveTower
import PromiseFilter

/-!
# Native selective ultrafilter supply under CH, avoiding the fixed MAD

The homogeneous tower is an actual internal set. Its internally
free ultrafilter extension contains every level and hence decides
every pair relation. Each old actor's literal complement is large.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Combinatorics FilterZF

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w A X Y : M.Domain}

theoremₛ tail_to_finite_error (hw : M.IsOmega w) (sub : M.MemberSubset X w)
    (tail : TailSub_d M w X Y) : Fe_subset_d pairs w X Y := by
  obtain_dep ⟨t,ht,fit⟩ := tail
  obtain_dep ⟨s,succ,hs⟩ := hw.1.2 t ht
  refine ⟨s,⟨s,hs,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩,fun x hx => ?_⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare x (sub x hx) t ht with eq | lt | gt
  · exact Or.inr ((succ x).mpr (Or.inr eq))
  · exact Or.inr ((succ x).mpr (Or.inl lt))
  exact Or.inl (fit x hx gt)

structure NativeSelective (I : kpair_convention_l.Interpretation M) (w A U : M.Domain) : Prop where
  free : Stem.Limit.Free I w U
  ramsey : ∀ R, ∃ X, M.mem X U ∧ HomPair_d M R X
  avoids : ∀ a, M.mem a A → ∃ B, M.mem B U ∧
    ∀ x, M.mem x B ↔ M.mem x w ∧ ¬ M.mem x a

/-- Actual selective supply in every ZFC model satisfying the stated
internal CH cardinal comparison. No external transitivity or standard
omega hypothesis occurs. -/
theoremₛ selective_supply_CH_native {κ P} (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A) (one : M.IsHartogsNumber pairs κ w)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P) :
    ∃ U, NativeSelective pairs w A U := by
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  obtainₛ D,pow := ⟪𝒫(W)⟫
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨p,pp⟩ := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨q,pq⟩ := ZF.power_injection_l pairs zf pow power pp
  obtain_dep ⟨g,gg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨E,enum⟩ := ZF.exists_compositionInjection zf pairs pq gg.1
  obtain_dep ⟨F,fn,levels⟩ := selective_tower Z hw fam one power enum
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have pos X (hx : M.mem X S) : Positive_d pairs w A X := by
    obtain_dep ⟨i,ix⟩ := (ran X).mp hx
    exact (levels i (fn.input_mem_of_pairMember ix) X ix).1
  have sets X (hx : M.mem X S) : M.MemberSubset X w ∧ ¬ Finite_d pairs w X :=
    ⟨(pos X hx).1,(Characteristics.infinite_iff Z hw (pos X hx).1).mpr
      (positive_infinite Z hw (pos X hx)).2⟩
  have chain X (hx : M.mem X S) Y (hy : M.mem Y S) :
      Fe_subset_d pairs w X Y ∨ Fe_subset_d pairs w Y X := by
    obtain_dep ⟨i,ix⟩ := (ran X).mp hx
    obtain_dep ⟨j,jy⟩ := (ran Y).mp hy
    have hi := fn.input_mem_of_pairMember ix
    have hj := fn.input_mem_of_pairMember jy
    rcases one.1.wellOrder.linear.compare i hi j hj with eq | ij | ji
    · have e := fn.1.2 i X Y ix ((Z.1.eq_of_same_members i j eq).symm ▸ jy)
      subst Y
      obtain_dep ⟨o,_,ho⟩ := hw.1.1
      exact Or.inl (tail_to_finite_error Z hw (sets X hx).1 ⟨o,ho,fun _ h _ => h⟩)
    · exact Or.inr (tail_to_finite_error Z hw (sets Y hy).1
        ((levels j hj Y jy).2.2 i ij X ix))
    exact Or.inl (tail_to_finite_error Z hw (sets X hx).1
      ((levels i hi X ix).2.2 j ji Y jy))
  obtain_dep ⟨U,ultra,inf,inc⟩ := fi_almost_chain_ultrafilter_l pairs Z hw sets chain
  have hom_source R : ∃ X, M.mem X U ∧ Positive_d pairs w A X ∧ HomPair_d M R X := by
    obtain_dep ⟨T,cut⟩ := KP.intersection_exists_d kp W R
    have td := (pow T).mpr (fun t ht => ((cut t).mp ht).1)
    obtain_dep ⟨i,hi,ti⟩ := enum.1.2.2 T td
    obtain_dep ⟨X,_,ix⟩ := fn.2.2 i hi
    have h := levels i hi X ix
    have edge x (hx : M.mem x X) y (hy : M.mem y X) :
        Entry_d M x y T ↔ Entry_d M x y R := by
      constructor
      · rintro ⟨p,pair,pt⟩
        exact ⟨p,pair,((cut p).mp pt).2⟩
      rintro ⟨p,pair,pr⟩
      exact ⟨p,pair,(cut p).mpr ⟨(prod p).mpr ⟨x,h.1.1 x hx,y,h.1.1 y hy,pair⟩,pr⟩⟩
    refine ⟨X,inc X ((ran X).mpr ⟨i,ix⟩),h.1,?_⟩
    exact (h.2.1 T ti).imp
      (fun h x hx y hy xy => (edge x hx y hy).mp (h x hx y hy xy))
      (fun h x hx y hy xy e => h x hx y hy xy ((edge x hx y hy).mpr e))
  refine ⟨U,⟨⟨ultra,inf⟩,fun R => ?_,?_⟩⟩
  · obtain_dep ⟨X,xu,_,mono⟩ := hom_source R
    exact ⟨X,xu,mono⟩
  intro a ha
  obtainₛ R,rprod := ⟪a × w⟫ using pairs
  obtain_dep ⟨X,xu,xp,hm⟩ := hom_source R
  have big := positive_infinite Z hw xp
  have disj : ∀ x, M.mem x X → ¬ M.mem x a := by
    rcases hm with yes | no
    · have xa : M.MemberSubset X a := by
        intro x hx
        obtain_dep ⟨y,hy,xy⟩ := big.2 x (xp.1 x hx)
        obtain_dep ⟨p,pair,pr⟩ := yes x hx y hy xy
        obtain_dep ⟨x',xx,y',_,code⟩ := (rprod p).mp pr
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
        exact xx
      obtain_dep ⟨o,emp,ho⟩ := hw.1.1
      obtain_dep ⟨L,sing⟩ := KP.exists_insert kp o a
      have single : ∀ b, M.mem b L ↔ b=a := fun b =>
        (sing b).trans ⟨fun h => h.resolve_left (emp b),Or.inr⟩
      have fin := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw emp) sing
      exact (xp.2 ⟨xp.1,L,fun b hb => ((single b).mp hb).symm ▸ ha,fin,o,ho,
        fun x hx _ => ⟨a,(single a).mpr rfl,xa x hx⟩⟩).elim
    intro x hx xa
    obtain_dep ⟨y,hy,xy⟩ := big.2 x (xp.1 x hx)
    obtain_dep ⟨p,pair⟩ := pairs.total x y
    exact no x hx y hy xy ⟨p,pair,(rprod p).mpr ⟨x,xa,y,xp.1 y hy,pair⟩⟩
  obtainₛ B,compl := ⟪x ∈ w | ¬ x ∈ a⟫
  have xb : M.MemberSubset X B := fun x hx => (compl x).mpr ⟨xp.1 x hx,disj x hx⟩
  exact ⟨B,ultra.1.2.2.1 X B xu xb (fun x hx => ((compl x).mp hx).1),compl⟩

#print axioms tail_to_finite_error
#print axioms selective_supply_CH_native
end Formalizations.MeetingMADNegativeInner
