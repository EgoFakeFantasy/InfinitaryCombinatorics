import Formalizations.CHBracket.RowAdvance

/-!
# Union of a track with a common countable support bound

The index set itself can have arbitrary cofinality. Taking the range and
union internally gives a genuine set of the model, and its coordinates
still lie in the previously fixed bound.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}

include Z in
theoremₛ unite_rows (o : S.IsOrdinal i) (lim : S.IsUnionOf i i)
    (fn : S.IsSetFunction pairs G) (dom : S.IsDomainOf pairs i G)
    (rows : ∀ {j x}, Entry_d S j x G → Row_d S j x)
    (runs : ∀ j k x y, S.mem j k → Entry_d S j x G → Entry_d S k y G →
      S.IsRestrictionOf pairs x y j)
    (bounds : ∀ j x, Entry_d S j x G → Within_d (S := S) K x) :
    ∃ r, Row_d S i r ∧ Within_d (S := S) K r ∧
      ∀ j x, Entry_d S j x G → S.IsRestrictionOf pairs x r j := by
  have prior {j x} (e : Entry_d S j x G) : S.mem j i := (dom j).mpr ⟨x,e⟩
  obtain ⟨X,t⟩ := ZF.exists_range_of_setFunction zf pairs fn dom
  obtain ⟨r,m⟩ := KP.exists_union kp X
  have mem v : S.mem v r ↔ ∃ j x, Entry_d S j x G ∧ S.mem v x := by
    constructor
    · intro e
      obtain ⟨x,hx,hv⟩ := (m _).mp e
      obtain ⟨j,h⟩ := (t _).mp hx
      exact ⟨j,x,h,hv⟩
    · rintro ⟨j,x,h,hv⟩
      exact (m _).mpr ⟨x,(t _).mpr ⟨j,h⟩,hv⟩
  have edge n s : Entry_d S n s r ↔ ∃ j x, Entry_d S j x G ∧ Entry_d S n s x := by
    constructor
    · rintro ⟨v,f,d⟩
      obtain ⟨j,x,h,hv⟩ := (mem _).mp d
      exact ⟨j,x,h,v,f,hv⟩
    · rintro ⟨j,x,h,v,f,d⟩
      exact ⟨v,f,(mem _).mpr ⟨j,x,h,d⟩⟩
  have res j x (e : Entry_d S j x G) : S.IsRestrictionOf pairs x r j := by
    refine ⟨(rows e).graph,fun n s => ⟨fun w => ⟨(rows e).domain _ _ w,
      (edge _ _).mpr ⟨j,x,e,w⟩⟩,?_⟩⟩
    rintro ⟨nj,f⟩
    obtain ⟨k,y,d,v⟩ := (edge _ _).mp f
    rcases o.wellOrder.linear.compare _ (prior e) _ (prior d) with a | a | a
    · have eq := Z.1.eq_of_same_members _ _ a
      subst k
      exact (fn.2 _ _ _ d e) ▸ v
    · exact ((runs _ _ _ _ a e d).2 _ _).mpr ⟨nj,v⟩
    · exact (((runs _ _ _ _ a d e).2 _ _).mp v).2
  have domain n s (d : Entry_d S n s r) : S.mem n i := by
    obtain ⟨j,x,e,f⟩ := (edge _ _).mp d
    exact o.transitive _ (prior e) _ ((rows e).domain _ _ f)
  refine ⟨r,⟨?_,?_,domain⟩,?_,res⟩
  · intro v hv
    obtain ⟨j,x,e,f⟩ := (mem _).mp hv
    exact (rows e).graph _ f
  · intro n s t' ns nt
    obtain ⟨j,hj,nj⟩ := (lim _).mp (domain _ _ ns)
    obtain ⟨x,e⟩ := (dom _).mp hj
    exact (rows e).functional n s t' (((res _ _ e).2 _ _).mpr ⟨nj,ns⟩)
      (((res _ _ e).2 _ _).mpr ⟨nj,nt⟩)
  · intro n s d
    obtain ⟨j,x,e,f⟩ := (edge _ _).mp d
    exact bounds j x e _ _ f

variable {P : Run S κ}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Track
variable (run : Track P D V K α a b u p q i G)
include run

theorem row (e : Entry_d S j x G) : Row_d S j x := by
  obtain ⟨C,_,_,h,hx,_⟩ := run.line _ _ e
  obtain ⟨T,t⟩ := (P.it.1.relations.2.2 j).mp ((P.it.1.conditions.2.2 j).mpr ⟨C,h⟩)
  exact (P.it.1.stages _ _ _ h t).rows _ hx

theorem unite (o : S.IsOrdinal i) (lim : S.IsUnionOf i i) :
    ∃ r, Row_d S i r ∧ Within_d (S := S) K r ∧
      ∀ j x, Entry_d S j x G → S.IsRestrictionOf I x r j := by
  refine unite_rows P.z o lim run.fn run.dom (fun e => run.row e) run.runs ?_
  intro j x e
  obtain ⟨_,_,_,_,_,k,_⟩ := run.line _ _ e
  exact k

end Track
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
