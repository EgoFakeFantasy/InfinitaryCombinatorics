import CantorAllowance
import LocalReduction

/-! The clopen union read from an arbitrary bounded row of a slalom. -/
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

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Batch_d / batch_m (w B f E s i I) in M using J :=
  ⟪∀ C, C ∈ I ↔ C ∈ B ∧ (∃ a, entry_sat_l(C,a,E) ∧ entry_sat_l(i,a,s)) ∧
    ∀ m, entry_sat_l(i,m,f) → tiny_sat_l(w,m,C)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Aggregate_d / aggregate_m (w B f E s i U) in M using J :=
  ⟪∃ I, batch_sat_l(w,B,f,E,s,i,I) ∧ Formula.satisfies_isUnion_iff(U,I)⟫

theoremₛ aggregate (book' : Book_d M w P B) (qp : pow Q P) (f E s i : M.Domain) :
    ∃ U, M.mem U Q ∧ Aggregate_d pairs w B f E s i U := by
  obtainₛ I,cut := ⟪C ∈ B | (∃ a, entry_sat_l(C,a,E) ∧ entry_sat_l(i,a,s)) ∧
    ∀ m, entry_sat_l(i,m,f) → tiny_sat_l(w,m,C)⟫ using pairs
  obtainₛ U,un := ⟪⋃I⟫
  refine ⟨U,(qp U).mpr ?_,I,cut,un⟩
  intro x hx
  obtain_dep ⟨C,hc,xc⟩ := (un x).mp hx
  exact ((book' C).mp ((cut C).mp hc).1).1 x xc

theoremₛ batch_size (names : M.IsSetInjectionFromTo pairs E B w)
    (bound : WidthCoding.Bounded pairs w h s) (hi : M.mem i w)
    (read : Batch_d pairs w B f E s i I) :
    ∃ k, M.mem k w ∧ ent i k h ∧ card I k := by
  obtain_dep ⟨k,hk,ik,A,size,slot⟩ := bound i hi
  obtainₛ g,fn,law := ⟪C ∈ I ↦ a ∈ A | entry_sat_l(C,a,E) ∧ entry_sat_l(i,a,s)⟫ using pairs
  case total => exact fun C hc => ((read C).mp hc).2.1
  case unique => exact fun C _ a b p q => names.1.1.2 C a b p.1 q.1
  case bound => exact fun C a _ p => slot a (names.1.output_mem_of_pairMember p.1) p.2
  exact ⟨k,hk,ik,trans Z ⟨g,fn,fun C D a ca da => names.2 C D a
    ((law C a).mp ca).2.1 ((law D a).mp da).2.1⟩ size⟩

/-- Discard unaffordable codes before taking the union. This keeps
the sum estimate valid for every slalom, including those which do
not capture any of the chosen tests. -/
theoremₛ aggregate_cost (hw : M.IsOmega w) (book' : Book_d M w P B)
    (names : M.IsSetInjectionFromTo pairs E B w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (pay : ∀ i m, ent i m f → Allows_d pairs h i m)
    (bound : WidthCoding.Bounded pairs w h s) (hi : M.mem i w)
    (read : Aggregate_d pairs w B f E s i U) : Clopen_d M w P U ∧
      ∀ j, M.mem j w → M.SuccessorOf j i → Tiny_d pairs w j U := by
  obtain_dep ⟨I,cut,un⟩ := read
  obtain_dep ⟨k,hk,ik,size⟩ := batch_size Z names bound hi cut
  obtain_dep ⟨m,_,im⟩ := ff.2.2 i hi
  refine ⟨clopen_finite_union Z hw ⟨k,hk,size⟩
    (fun C hc => (book' C).mp ((cut C).mp hc).1) un,?_⟩
  exact fun _ hj r => pay_row Z hw hj r fh ik (pay i m im) size
    (fun C hc => ((cut C).mp hc).2.2 m im) (fun x => (un x).mp)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
