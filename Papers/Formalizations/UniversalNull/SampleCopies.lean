import Formalizations.UniversalNull.SampleWeighted
import Formalizations.UniversalNull.Main

/-! A fixed set of voters for all finite experiments. A natural-number
tag retains repeated occurrences of the same two-valued state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Copies_d / copies_m (w A R z J F) in M using K₀ :=
  ⟪panel_sat_l(A,R,z,J,F) ∧ ∀ l ∈ w, ∀ Y, state_sat_l(A,R,z,Y) →
    ∀ j, kpair_sat_l(j,l,Y) → j ∈ J ∧ entry_sat_l(j,Y,F)⟫

theoremₛ copies (w A R z : M.Domain) : ∃ J F, Copies_d pairs w A R z J F := by
  obtainₛ Q,pow := ⟪𝒫(A)⟫
  obtainₛ C,cut := ⟪Y ∈ Q | state_sat_l(A,R,z,Y)⟫ using pairs
  obtainₛ J,prod' := ⟪w × C⟫ using pairs
  obtain_dep ⟨_,F,_,fn,read⟩ := projections Z prod'
  have st j Y (jy : ent j Y F) := (cut Y).mp (fn.output_mem_of_pairMember jy)
  refine ⟨J,F,⟨Q,pow,⟨fn.1,fn.2.1,?_⟩,fun j Y jy => (st j Y jy).2⟩,?_⟩
  · intro j hj
    obtain_dep ⟨Y,_,jy⟩ := fn.2.2 j hj
    exact ⟨Y,(st j Y jy).1,jy⟩
  intro l hl Y state j key
  have yc := (cut Y).mpr ⟨(pow Y).mpr state.1.1,state⟩
  exact ⟨(prod' j).mpr ⟨l,hl,Y,yc,key⟩,(read l hl Y yc j key).2⟩

theoremₛ copy_trial (hw : M.IsOmega w) (all : Copies_d pairs w A R z J F)
    (panel : Panel_d pairs A R z N G) (sub : M.MemberSubset U N)
    (fin : Finite_d pairs w U) (inh : ∃ j, M.mem j U) :
    ∃ V, M.MemberSubset V J ∧ Finite_d pairs w V ∧ (∃ j, M.mem j V) ∧
      ∀ x k, Enough_d pairs G k x U → Enough_d pairs F k x V := by
  obtain_dep ⟨_,_,fn,states⟩ := panel
  obtain_dep ⟨l,hl,f,inj⟩ := fin
  have lw := (hw.isOrdinal kp).transitive.memberSubset hl
  obtainₛ g,fg,read := ⟪a ∈ U ↦ j ∈ J | ∃ i Y, entry_sat_l(a,i,f) ∧ entry_sat_l(a,Y,G) ∧
    kpair_sat_l(j,i,Y)⟫ using pairs
  case total =>
    intro a ha
    obtain_dep ⟨i,_,ai⟩ := inj.1.2.2 a ha
    obtain_dep ⟨Y,_,ay⟩ := fn.2.2 a (sub a ha)
    obtain_dep ⟨j,key⟩ := (pairs).total i Y
    exact ⟨j,i,Y,ai,ay,key⟩
  case unique =>
    rintro a _ j k ⟨i,Y,ai,ay,key⟩ ⟨v,W,av,aw,key'⟩
    have eq := inj.1.1.2 a i v ai av
    have eq' := fn.1.2 a Y W ay aw
    subst v
    subst W
    exact kpair_unique_l M Z.1 key key'
  case bound =>
    rintro a j _ ⟨i,Y,ai,ay,key⟩
    exact (all.2 i (lw i (inj.1.output_mem_of_pairMember ai)) Y (states a Y ay) j key).1
  have one a b j (aj : ent a j g) (bj : ent b j g) : a = b := by
    obtain_dep ⟨_,i,_,ai,_,key⟩ := (read a j).mp aj
    obtain_dep ⟨_,v,_,bv,_,key'⟩ := (read b j).mp bj
    exact inj.2 a b i ai ((kpair_injective_l M key' key).1 ▸ bv)
  obtainₛ V,ran := ⟪ranₛ(g)⟫
  have size := family_size Z fg ran
  refine ⟨V,fun j h => ((ran j).mp h).elim fun _ aj => fg.output_mem_of_pairMember aj,
    ⟨l,hl,trans Z size ⟨f,inj⟩⟩,?_,?_⟩
  · obtain_dep ⟨a,ha⟩ := inh
    obtain_dep ⟨j,_,aj⟩ := fg.2.2 a ha
    exact ⟨j,(ran j).mpr ⟨a,aj⟩⟩
  intro x k ok Y part
  obtainₛ X,cut := ⟪a ∈ U | vote_sat_l(G,x,a)⟫
  obtainₛ h,fh,edge := ⟪a ∈ X ↦ j ∈ Y | entry_sat_l(a,j,g)⟫ using pairs
  case total =>
    intro a ha
    obtain_dep ⟨j,_,aj⟩ := fg.2.2 a ((cut a).mp ha).1
    exact ⟨j,aj⟩
  case unique => exact fun a _ j v => fg.1.2 a j v
  case bound =>
    intro a j ha aj
    obtain_dep ⟨_,W,aw,xw⟩ := (cut a).mp ha
    obtain_dep ⟨_,i,D,ai,ad,key⟩ := (read a j).mp aj
    have jd := (all.2 i (lw i (inj.1.output_mem_of_pairMember ai)) D (states a D ad) j key).2
    exact (part j).mpr ⟨(ran j).mpr ⟨a,aj⟩,D,jd,(fn.1.2 a W D aw ad) ▸ xw⟩
  have xy : card X Y := ⟨h,fh,fun a b j aj bj =>
    one a b j ((edge a j).mp aj).2 ((edge b j).mp bj).2⟩
  obtain_dep ⟨D,kx,ud⟩ := ok X cut
  obtainₛ E,ky := ⟪k × Y⟫ using pairs
  exact ⟨E,ky,trans Z size (trans Z ud (product Z kx ky (refl Z k) xy))⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
