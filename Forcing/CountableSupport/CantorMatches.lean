import CantorMiddle

/-! Prefix coding for the two cross inequalities in Cichoń's diagram. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open WidthCoding

variable (M : Structure.{u}) in
set_predicate Prefixes_d / prefixes_m (w P E f x g) in M :=
  ⟪∀ i ∈ w, ∃ k C a, entry_sat_l(i,k,f) ∧ tube_sat_l(P,k,x,C) ∧
    entry_sat_l(C,a,E) ∧ entry_sat_l(i,a,g)⟫

theoremₛ prefixes (book' : Book_d M w P B) (names : M.IsSetInjectionFromTo pairs E B w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (x : M.Domain) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Prefixes_d M w P E f x g := by
  obtainₛ g,fn,read := ⟪i ∈ w ↦ a ∈ w | ∃ k C, entry_sat_l(i,k,f) ∧
    tube_sat_l(P,k,x,C) ∧ entry_sat_l(C,a,E)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := ff.2.2 i hi
    obtain_dep ⟨C,cyl⟩ := tube Z P k x
    obtain_dep ⟨a,_,ca⟩ := names.1.2.2 C ((book' C).mpr (clopen_tube hk cyl))
    exact ⟨a,k,C,ik,cyl,ca⟩
  case unique =>
    rintro i _ a b ⟨k,C,ik,c,ca⟩ ⟨l,D,il,d,db⟩
    have eq := ff.1.2 i k l ik il
    subst l
    have same := Z.1.eq_of_same_members C D (fun y => (c y).trans (d y).symm)
    subst D
    exact names.1.1.2 C a b ca db
  case bound =>
    rintro i a _ ⟨_,_,_,_,ca⟩
    exact names.1.output_mem_of_pairMember ca
  refine ⟨g,fn,?_⟩
  intro i hi
  obtain_dep ⟨a,_,ia⟩ := fn.2.2 i hi
  obtain_dep ⟨_,k,C,ik,c,ca⟩ := (read i a).mp ia
  exact ⟨k,C,a,ik,c,ca,ia⟩

/-- Matching the code of a point's initial segments infinitely
often puts that point in the decoded null set. -/
theoremₛ match_mem (hw : M.IsOmega w) (power : pow P w) (book' : Book_d M w P B)
    (ff : M.IsSetFunctionFromTo pairs f w w) (xp : M.mem x P)
    (fg : M.IsSetFunctionFromTo pairs g w w) (code : Prefixes_d M w P E f x g) (dec : Decode_d pairs w P B f E s Y)
    (hit : Stem.Matches_d M w s g) : M.mem x Y := by
  obtain_dep ⟨G,row,read⟩ := dec
  refine (read x).mpr ⟨xp,?_⟩
  intro n hn
  obtain_dep ⟨i,hi,ni,b,_,ib,ig⟩ := hit n hn
  obtain_dep ⟨k,C,a,ik,cyl,ca,ia⟩ := code i hi
  have hk := ff.output_mem_of_pairMember ik
  obtain_dep ⟨U,iu,I,cut,un⟩ := row i hi
  have cost := tube_bits Z hw power hk (fun _ h => h) (refl Z k) cyl
  have late : ¬ M.mem i n := fun e =>
    KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive n ni i e)
  refine ⟨i,hi,late,U,iu,(un x).mpr ⟨C,(cut C).mpr ⟨(book' C).mpr
    (clopen_tube hk cyl),?_,fun m im => ff.1.2 i k m ik im ▸ cost⟩,
    (cyl x).mpr ⟨xp,agree_self k x⟩⟩⟩
  exact ⟨a,ca,fg.1.2 i b a ig ia ▸ ib⟩

theoremₛ one_row (hw : M.IsOmega w) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧
      ∀ s, M.IsSetFunctionFromTo pairs s w w → WidthCoding.Bounded pairs w h s := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨l,t,hl⟩ := hw.1.2 o ho
  obtain_dep ⟨h,fh,read⟩ := ZF.exists_constantFunction zf pairs (source := w) hl
  refine ⟨h,fh,?_⟩
  intro s fs i hi
  obtain_dep ⟨a,_,ia⟩ := fs.2.2 i hi
  obtain_dep ⟨A,u⟩ := KP.exists_singleton kp a
  obtain_dep ⟨g,fg,_⟩ := ZF.exists_constantFunction zf pairs (source := A) t.predecessor_mem
  exact ⟨l,hl,(read i l).mpr ⟨hi,rfl⟩,A,⟨g,fg,fun x y _ e d =>
    ((u x).mp (fg.input_mem_of_pairMember e)).trans ((u y).mp (fg.input_mem_of_pairMember d)).symm⟩,
    fun x _ ix => (u x).mpr (fs.1.2 i x a ix ia)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
