import Formalizations.CHBracket.QuotientFinite
import Formalizations.CHBracket.QuotientGraph

/-!
# The independent product partition inside the generic extension

The order, partition and subjoin predicates are expressed by
membership formulas. Their quantifiers now range over sets of the
extension. In particular even a colour set selected there can be used.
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

namespace Cuts
variable {w κ : S.Domain}

namespace Independent
variable {Q R B V X Y H a b c p q r s x y u v : S.Domain}

set_predicate Partition_d / partition_m (d B V H) in S :=
  ⟪(∀ a ∈ d, ∃ U, rd_entry0_sat_l(a,U,H)) ∧
    (∀ a U W, rd_entry0_sat_l(a,U,H) → rd_entry0_sat_l(a,W,H) →
      Formula.satisfies_extensionalEq_iff_eq(U,W)) ∧
    (∀ a U, rd_entry0_sat_l(a,U,H) → a ∈ d ∧ open_sat_l(B,V,U)) ∧
    (∀ a b U W p, rd_entry0_sat_l(a,U,H) → rd_entry0_sat_l(b,W,H) → p ∈ U → p ∈ W →
      Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    ∀ p ∈ B, ∃ q ∈ B, rd_entry0_sat_l(q,p,V) ∧ ∃ a U, rd_entry0_sat_l(a,U,H) ∧ q ∈ U⟫

set_predicate Join_d / join_m (B V H K W) in S :=
  ⟪∀ p, p ∈ W ↔ p ∈ B ∧ sumAt_sat_l(B,V,H,K,p)⟫

end Independent
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}

variable (g : P.Graph H)
include g

theorem partition : Independent.Partition_d (S := A.N) (A.e d) P.B P.V H := by
  refine ⟨fun _ i => P.total g i,fun _ _ _ i j => P.unique g i j,
    fun _ _ i => P.value g i,?_,?_⟩
  · intro a b U V p k l m n
    obtain ⟨x,_,_,rfl,_,_⟩ := P.read g k
    obtain ⟨y,_,_,rfl,_,_⟩ := P.read g l
    have v := (P.value g k).2.1 _ m
    obtain ⟨r,s,i,j,o⟩ := P.parts v
    exact congrArg A.e (P.L.same_piece t.gen t.partition i j
      ((P.piece g v o).mp ⟨_,k,m⟩) ((P.piece g v o).mp ⟨_,l,n⟩))
  intro p k
  obtain ⟨r,s,i,j,o⟩ := P.parts k
  obtain ⟨x,y,l,m,e,f,a,_,h⟩ := P.L.pieces t.gen t.partition i j
  obtain ⟨q,u,v⟩ := P.pair l m
  exact ⟨q,u,(P.le u k v o).mpr ⟨e,f⟩,A.e a,(P.piece g u v).mpr h⟩

theorem join (s' : t.C.source.Sum t.H X Y) (v : P.Trace Y V) :
    Independent.Join_d (S := A.N) P.B P.V H (A.e X) V := by
  intro p
  constructor
  · intro i
    have m := ((v _).mp i).1
    obtain ⟨r,s,g',j,o⟩ := P.parts m
    have a := (P.L.subjoin t.gen t.partition s' g' j).mp ((P.trace_iff v m o).mp i)
    refine ⟨m,?_⟩
    intro q k e
    obtain ⟨x,y,l,n,h⟩ := P.parts k
    obtain ⟨u,w⟩ := (P.le k m h o).mp e
    obtain ⟨z,b,r',s'',f,a',c,t',k'⟩ := a x y l n u w
    obtain ⟨q',b',h'⟩ := P.pair r' s''
    exact ⟨q',b',(P.le b' k h' h).mpr ⟨f,a'⟩,A.e c,A.mem_iff.mpr t',(P.piece g b' h').mpr k'⟩
  rintro ⟨m,f⟩
  obtain ⟨r,s,i,j,o⟩ := P.parts m
  apply (P.trace_iff v m o).mpr
  apply (P.L.subjoin t.gen t.partition s' i j).mpr
  intro x y l n k h
  obtain ⟨q,b,z⟩ := P.pair l n
  obtain ⟨q',b',e,c,a,u,v',r'⟩ := f _ b ((P.le b m z o).mpr ⟨k,h⟩)
  obtain ⟨x',y',t',s'',z'⟩ := P.parts b'
  obtain ⟨i',j'⟩ := (P.le b' b z' z).mp e
  obtain ⟨a',l',rfl⟩ := (A.map.full _ _).mp a
  exact ⟨x',y',t',s'',i',j',a',l',(P.piece g b' z').mp ⟨_,v',r'⟩⟩

theorem all_joins {K} (s : A.N.MemberSubset K (A.e d)) :
    ∃ X U Y V, M.MemberSubset X d ∧ A.e X = K ∧
      M.mem U t.T.D.U ∧ t.C.Band t.table X U ∧ t.π.Maps U Y ∧ t.C.source.Sum t.H X Y ∧
      P.Trace Y V ∧ Independent.Join_d (S := A.N) P.B P.V H K V := by
  obtain ⟨X,l,rfl⟩ := t.pull_colours s
  obtain ⟨U,Y,m,b,h,k,_⟩ := t.continuations l
  obtain ⟨V,v⟩ := P.trace Y
  exact ⟨X,U,Y,V,l,rfl,m,b,h,k,v,P.join g k v⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
