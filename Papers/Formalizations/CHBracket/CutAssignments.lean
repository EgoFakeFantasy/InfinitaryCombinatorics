import Formalizations.CHBracket.CutFiniteMeet
import Formalizations.CHBracket.CutProjection

/-!
# Backwards assignment of Boolean values

A node is labelled by an allowable value below the projections of all
its children's labels. We solve this constraint for internal well-founded
trees. The argument uses subsets of the tree in the ambient model.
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
variable {J i j p q a b c x y : S.Domain}
variable {B R L I N E K A F G U V W X D Y : S.Domain}

namespace Backward

set_predicate Continuation_d / continuation_m (B R L i U V) in S :=
  ⟪∃ W, W ⊆ B ∧ Projection_d(B,R,L,i,V,W) ∧ U ⊆ W⟫

set_predicate Labelling_d / labelling_m (B R L I N E K A F) in S :=
  ⟪∀ x ∈ N, ∀ U, rd_entry0_sat_l(x,U,F) →
    U ∈ K ∧ rd_entry0_sat_l(x,U,A) ∧
    (∀ V, rd_entry0_sat_l(x,V,F) → Formula.satisfies_extensionalEq_iff_eq(U,V)) ∧
    ∀ y ∈ N, rd_entry0_sat_l(x,y,E) → ∃ V, rd_entry0_sat_l(y,V,F) ∧
      ∀ i, rd_entry0_sat_l(x,i,I) → Continuation_d(B,R,L,i,U,V)⟫

def Founded (S : Structure.{1}) (N E : S.Domain) :=
  ∀ X, S.MemberSubset X N → (∃ x, S.mem x X) →
    ∃ x, S.mem x X ∧ ∀ y, S.mem y X → ¬ Rd_entry_d x y E

theorem union_labelling (c : Chain S X)
    (s : ∀ G, S.mem G X → Labelling_d (S := S) B R L I N E K A G) (g : S.IsUnionOf F X) :
    Labelling_d (S := S) B R L I N E K A F := by
  intro x k U u
  obtain ⟨G,h,q⟩ := (Marking.union_read g).mp u
  obtain ⟨a,b,t,r⟩ := s G h _ k _ q
  refine ⟨a,b,?_,fun y l e => ?_⟩
  · intro V v
    obtain ⟨H,p,z⟩ := (Marking.union_read g).mp v
    exact (c _ h _ p).elim (fun j => (s H p _ k _ (Marking.subset j q)).2.2.1 _ z)
      (fun j => t _ (Marking.subset j z))
  obtain ⟨V,p,t'⟩ := r y l e
  exact ⟨V,(Marking.union_read g).mpr ⟨G,h,p⟩,t'⟩

include Z in
theoremₛ maximal_labelling (B R L I N E K A Y : S.Domain) :
    ∃ F, S.MemberSubset F Y ∧ Labelling_d (S := S) B R L I N E K A F ∧
      ∀ G, S.MemberSubset G Y → Labelling_d (S := S) B R L I N E K A G →
        S.MemberSubset F G → S.MemberSubset G F := by
  obtain ⟨H,h⟩ := ZF.exists_powerSet zf Y
  obtainₛ X, t := ⟪f ∈ H | labelling_sat_l(B,R,L,I,N,E,K,A,f)⟫
  obtain ⟨F,l,m⟩ := maximal Z X (by
    intro D s c
    obtain ⟨G,g⟩ := KP.exists_union kp D
    have u := union_labelling c (fun _ r => ((t _).mp (s _ r)).2) g
    refine ⟨G,(t _).mpr ⟨(h _).mpr ?_,u⟩,fun _ k _ p => (g _).mpr ⟨_,k,p⟩⟩
    intro z k
    obtain ⟨U,r,p⟩ := (g _).mp k
    exact (h _).mp ((t _).mp (s _ r)).1 _ p)
  exact ⟨F,(h _).mp ((t _).mp l).1,((t _).mp l).2,
    fun _ u v => m _ ((t _).mpr ⟨(h _).mpr u,v⟩)⟩

theorem insert_label (h : Labelling_d (S := S) B R L I N E K A F)
    (gap : ¬ ∃ U, Rd_entry_d x U F) (u : S.mem U K) (a : Rd_entry_d x U A)
    (step : ∀ y, S.mem y N → Rd_entry_d x y E → ∃ V, Rd_entry_d y V F ∧
      ∀ i, Rd_entry_d x i I → Continuation_d (S := S) B R L i U V)
    (add : ∀ y V, Rd_entry_d y V G ↔ Rd_entry_d y V F ∨ y = x ∧ V = U) :
    Labelling_d (S := S) B R L I N E K A G := by
  intro n k V v
  rcases (add _ _).mp v with f|⟨rfl,rfl⟩
  · have ne : n ≠ x := fun e => gap ⟨V,e ▸ f⟩
    obtain ⟨r,t,g,s⟩ := h n k V f
    refine ⟨r,t,fun _ p => g _ (((add _ _).mp p).resolve_right fun q => ne q.1),?_⟩
    intro y l e
    obtain ⟨W,w,b⟩ := s _ l e
    exact ⟨W,(add _ _).mpr (.inl w),b⟩
  refine ⟨u,a,fun _ p => (((add _ _).mp p).resolve_left (fun q => gap ⟨_,q⟩)).2.symm,?_⟩
  intro y l e
  obtain ⟨W,w,b⟩ := step _ l e
  exact ⟨W,(add _ _).mpr (.inl w),b⟩

end Backward
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
