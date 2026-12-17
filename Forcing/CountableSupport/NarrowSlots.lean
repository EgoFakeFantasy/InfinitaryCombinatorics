import FiniteThreshold
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! At most m members of an eventually different family can be localized
when slots have width at most m cofinally often. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X Y v R P N m t F H c a b D : M.Domain}

/-- Each tail has a slot with room for at most m values. -/
def Narrow (M : Structure.{u}) (w h m : M.Domain) : Prop :=
  ∀ t, M.mem t w → ∃ i, M.mem i w ∧ M.mem t i ∧
    ∀ d, Entry_d M i d h → M.MemberSubset d m

private theoremₛ finite_captured (hw : M.IsOmega w) (thin : Narrow M w h m)
    (sl : Bounded pairs w h s) (ed : EDFamily pairs w F)
    (hit : ∀ f, M.mem f F → Captures M w f s) (fin : Finite_d pairs w F) :
    M.CardinalLessOrEqual pairs F m := by
  obtain_dep ⟨a,ha,law⟩ := distinct_on_tail Z hw ed hit fin
  obtain_dep ⟨i,hi,ai,small⟩ := thin a ha
  obtain_dep ⟨d,_,id,B,⟨e,inj⟩,sub⟩ := sl i hi
  let ρ := (Definable.nilEnv w).push i
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 2) .newest (.bound 1) }
  have rel f x : φ.denote ρ f x ↔ Entry_d M i x f :=
    readₛ entry_sat_l M Z.1 ((ρ.push f).push x) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨U,fu,ev⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := F) (Y := B) (by
    intro f hf
    obtain_dep ⟨x,hx,ix⟩ := (ed.1 f hf).2.2 i hi
    exact ⟨x,sub x hx (law i hi ai f f hf hf x hx ix).1,(rel f x).mpr ix⟩)
  have mono : M.IsSetInjectionFromTo pairs U F B := by
    refine ⟨fu,?_⟩
    intro f g x fx gx
    have hf := fu.input_mem_of_pairMember fx
    have ix := (rel f x).mp (ev f x fx)
    exact (law i hi ai f g hf (fu.input_mem_of_pairMember gx) x
      ((ed.1 f hf).output_mem_of_pairMember ix) ix).2 ((rel g x).mp (ev g x gx))
  obtain_dep ⟨u,hu⟩ := ZF.exists_compositionInjection zf pairs mono inj
  obtain_dep ⟨v,hv⟩ := ZF.exists_inclusionInjection zf pairs (small d id)
  exact ZF.exists_compositionInjection zf pairs hu hv

/-- Take a subfamily of the specified internal size. -/
theoremₛ take_subfamily (size : M.CardinalLessOrEqual pairs a F) :
    ∃ D, M.MemberSubset D F ∧ M.Equinumerous pairs a D := by
  obtain_dep ⟨r,inj⟩ := size
  obtainₛ D, ran := ⟪ranₛ(r)⟫
  have sub : M.MemberSubset D F :=
    fun x hx => ((ran x).mp hx).elim fun _ h => inj.1.output_mem_of_pairMember h
  refine ⟨D,sub,r,⟨⟨inj.1.1,inj.1.2.1,?_⟩,inj.2⟩,?_⟩
  · intro i hi
    obtain_dep ⟨y,_,iy⟩ := inj.1.2.2 i hi
    exact ⟨y,(ran y).mpr ⟨i,iy⟩,iy⟩
  exact fun x hx => ((ran x).mp hx).imp (fun i h => ⟨inj.1.input_mem_of_pairMember h,h⟩)

/-- Any internally larger family contains a subfamily of size m+1.
The finite argument is applied to this subfamily, with no standardness
assumption on m. -/
theoremₛ small_of_finite_subsets (hw : M.IsOmega w) (hm : M.mem m w)
    (test : ∀ D, M.MemberSubset D F → Finite_d pairs w D → M.CardinalLessOrEqual pairs D m) :
    M.CardinalLessOrEqual pairs F m := by
  obtain_dep ⟨κ,card⟩ := ZFC.cardinal_rep_l pairs Z F
  have ord := hw.isOrdinal kp
  by_cases sub : M.MemberSubset κ m
  · obtain_dep ⟨f,hf⟩ := card.2.symm zf pairs
    obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs sub
    exact ZF.exists_compositionInjection zf pairs hf.1 hi
  have lt : M.mem m κ := by
    rcases KP.ordinal_trichotomy_l kp (ord.mem hm) card.1.1 with eq | lt | gt
    · exact (sub (eq ▸ fun _ h => h)).elim
    · exact lt
    exact (sub ((ord.mem hm).transitive.memberSubset gt)).elim
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 m hm
  have nk : M.MemberSubset n κ := by
    intro a ha
    rcases (sn a).mp ha with am | eq
    · exact card.1.1.transitive m lt a am
    exact (Z.1.eq_of_same_members a m eq).symm ▸ lt
  obtain_dep ⟨f,hf⟩ := card.2
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs nk
  obtain_dep ⟨D,df,eq⟩ := take_subfamily Z (ZF.exists_compositionInjection zf pairs hj hf.1)
  obtain_dep ⟨u,hu⟩ := eq.symm zf pairs
  obtain_dep ⟨l,hl⟩ := test D df ⟨n,hn,u,hu.1⟩
  obtain_dep ⟨r,mono⟩ := eq
  exact (ZF.finite_ordinal_not_le_l pairs zf hw n hn m sn.predecessor_mem
    (ZF.exists_compositionInjection zf pairs mono.1 hl)).elim

/-- Take a subfamily of the specified internal size. -/
theoremₛ take_ed_family (ed : EDFamily pairs w F) (size : M.CardinalLessOrEqual pairs a F) :
    ∃ D, M.MemberSubset D F ∧ EDFamily pairs w D ∧ M.Equinumerous pairs a D := by
  obtain_dep ⟨D,sub,eq⟩ := take_subfamily Z size
  exact ⟨D,sub,⟨fun x hx => ed.1 x (sub x hx),
    fun x y hx hy => ed.2 x y (sub x hx) (sub y hy)⟩,eq⟩

/-- A common finite width occurring arbitrarily late bounds the number of
members of a pairwise eventually different family caught by a single slalom. -/
theoremₛ narrow_captured (hw : M.IsOmega w) (hm : M.mem m w) (thin : Narrow M w h m)
    (sl : Bounded pairs w h s) (ed : EDFamily pairs w F)
    (hit : ∀ f, M.mem f F → Captures M w f s) : M.CardinalLessOrEqual pairs F m := by
  apply small_of_finite_subsets Z hw hm
  intro D sub fin
  exact finite_captured Z hw thin sl
    ⟨fun x hx => ed.1 x (sub x hx),fun x y hx hy => ed.2 x y (sub x hx) (sub y hy)⟩
    (fun x hx => hit x (sub x hx)) fin

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
