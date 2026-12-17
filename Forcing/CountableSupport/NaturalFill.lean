import LocalizationGeneric
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! A finite promise set admits a common strict bound at each
coordinate. This supplies legal new digits both for Hechler and for
eventually different forcing, without imposing a stronger order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
open Localization
variable {ω A T b i s F H n : M.Domain} {U : M.Domain → Prop} {R : BinarySchema 1}

theoremₛ nat_read (ω s F : M.Domain) :
    Admits (M := M) natStemTest ω s F ↔ NatStem_d pairs ω s F := by
  unfold Admits natStemTest
  exact readₛ natStem_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push s).push F)
    (.bound 2) (.bound 1) .newest

variable (M : Structure.{u}) in
set_predicate High_d / high_m (F i a) in M :=
  ⟪∀ f ∈ F, ∀ x, entry_sat_l(i,x,f) → x ∈ a⟫

theoremₛ high (hw : M.IsOmega ω) (hi : M.mem i ω) (fin : Finite_d pairs ω F)
    (good : ∀ f, M.mem f F → M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ a, M.mem a ω ∧ High_d M F i a := by
  obtain_dep ⟨X,val⟩ := values_exist Z i good
  obtain_dep ⟨k,hk,small⟩ := fin
  obtainₛ g,fn,read := ⟪f ∈ F ↦ x ∈ X | entry_sat_l(i,x,f)⟫ using pairs
  case total => exact fun f hf => ((good f hf).2.1 i).mp hi
  case unique => exact fun f hf => (good f hf).1.2 i
  case bound => exact fun f x hf fx => (val x).mpr ⟨f,hf,fx⟩
  have tiny : Finite_d pairs ω X := by
    refine ZF.finite_image_l pairs zf hw ⟨k,hk,small⟩ fn ?_
    intro x hx
    obtain_dep ⟨f,hf,fx⟩ := (val x).mp hx
    exact ⟨f,hf,(read f x).mpr ⟨hf,fx⟩⟩
  obtain_dep ⟨a,ha,sub⟩ := ZF.finite_nat_bound_l pairs zf hw tiny (by
    intro x hx
    obtain_dep ⟨f,hf,fx⟩ := (val x).mp hx
    exact (good f hf).output_mem_of_pairMember fx)
  exact ⟨a,ha,fun f hf x fx => sub x ((val x).mpr ⟨f,hf,fx⟩)⟩

variable (M : Structure.{u}) in
set_predicate FillNat_d / fillNat_m (s F n i a) in M :=
  ⟪entry_sat_l(i,a,s) ∨ (i ∉ n ∧ high_sat_l(F,i,a))⟫

def AcceptHigh (M : Structure.{u}) (R : BinarySchema 1) (ω : M.Domain) : Prop :=
  ∀ i a v f, M.mem i ω → M.mem a ω → KPair_d M v i a →
    (∀ x, Entry_d M i x f → M.mem x a) → Admits (M := M) R ω v f

theoremₛ natural_fill (hw : M.IsOmega ω) (hi : M.mem i ω)
    (accept : AcceptHigh M R ω) (ok : NatStem_d pairs ω s F) :
    ∃ t a, (∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo pairs t m ω) ∧
      Entry_d M i a t ∧ M.MemberSubset s t ∧
      ∀ v, M.mem v t → M.mem v s ∨ ∀ f, M.mem f F → Admits (M := M) R ω v f := by
  obtain_dep ⟨⟨n,hn,fn⟩,small,good⟩ := ok
  have ord := hw.isOrdinal kp
  obtain_dep ⟨l,hl,nl,il⟩ := common_length Z hw hn hi
  let ρ := (((Definable.nilEnv n).push s).push F).push n
  let φ : BinarySchema 3 := { code := closedₛ fillNat_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j a : φ.denote ρ j a ↔ FillNat_d M s F n j a :=
    readₛ fillNat_sat_l M Z.1 ((ρ.push j).push a) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := l) (Y := ω) (by
    intro j hj
    by_cases h : M.mem j n
    · obtain_dep ⟨a,ha,ja⟩ := fn.2.2 j h
      exact ⟨a,ha,(rel j a).mpr (Or.inl ja)⟩
    obtain_dep ⟨a,ha,large⟩ := high Z hw (ord.transitive.memberSubset hl j hj) small good
    exact ⟨a,ha,(rel j a).mpr (Or.inr ⟨h,large⟩)⟩)
  obtain_dep ⟨a,ia⟩ := (ft.2.1 i).mp il
  refine ⟨t,a,⟨l,hl,ft⟩,ia,?_,?_⟩
  · intro v hv
    obtain_dep ⟨j,x,vx⟩ := fn.1.1 v hv
    have jx : Entry_d M j x s := ⟨v,vx,hv⟩
    have jn := fn.input_mem_of_pairMember jx
    obtain_dep ⟨y,jy⟩ := (ft.2.1 j).mp (nl j jn)
    have jys := ((rel j y).mp (law j y jy)).resolve_right (fun bad => bad.1 jn)
    have eq := fn.1.2 j x y jx jys
    subst y
    obtain_dep ⟨w,wx,ht⟩ := jy
    exact kpair_unique_l M Z.1 wx vx ▸ ht
  intro v hv
  obtain_dep ⟨j,x,vx⟩ := ft.1.1 v hv
  have jx : Entry_d M j x t := ⟨v,vx,hv⟩
  rcases (rel j x).mp (law j x jx) with ⟨w,wx,ws⟩ | ⟨_,fresh⟩
  · exact Or.inl (kpair_unique_l M Z.1 wx vx ▸ ws)
  exact Or.inr (fun f hf => accept j x v f
    (ord.transitive.memberSubset hl j (ft.input_mem_of_pairMember jx))
    (ft.output_mem_of_pairMember jx) vx (fresh f hf))

end Stem
end InfinitaryCombinatorics.CountableSupport
