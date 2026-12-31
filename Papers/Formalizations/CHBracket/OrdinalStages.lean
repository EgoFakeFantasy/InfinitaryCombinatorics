import Formalizations.CHBracket.OrdinalLaws
import Formalizations.CHBracket.OrdinalPresentation

/-!
# Boundedness and order on traces of the iteration

The code of every condition in a fixed initial segment is bounded by
one ordinal below the inaccessible length.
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

variable {κ X Y A B R Q : S.Domain}
variable {D V E F G H L i j p q r a b : S.Domain}

open Cuts
namespace Run
variable (P : Run S κ) (h : P.Row κ D V)
    (C : Presentation (pairing P.z) κ D V P.F B R L F)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
include C

include h in
theorem numbered_order : Poset_d (S := S) B R := by
  have o := (P.stable h).1.order
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨p,hp,u⟩ := C.onto a ha
    exact (C.read_order o u u).mpr (o.refl p hp)
  · intro a ha b hb c hc ab bc
    obtain ⟨p,hp,u⟩ := C.onto a ha
    obtain ⟨q,hq,v⟩ := C.onto b hb
    obtain ⟨r,hr,w⟩ := C.onto c hc
    exact (C.read_order o u w).mpr (o.trans p q r hp hq hr
      ((C.read_order o u v).mp ab) ((C.read_order o v w).mp bc))
  intro a ha b hb ab ba
  obtain ⟨_,_,u⟩ := C.onto a ha
  obtain ⟨_,_,v⟩ := C.onto b hb
  exact (C.same u v).mpr ⟨(C.read_order o u v).mp ab,(C.read_order o v u).mp ba⟩

theorem on_level (ik : S.mem i κ) (row : P.Row i X Y) (x : S.mem p X)
    (u : Entry_d S p a F) : Entry_d S i a L :=
  (C.levels.2 _ _).mpr ⟨ik,(C.bounds u).2,X,row.1,p,x,u⟩

theorem from_level (row : P.Row i X Y) (l : Entry_d S i a L) :
    ∃ p, S.mem p X ∧ Entry_d S p a F := by
  obtain ⟨_,_,T,it,r⟩ := (C.levels.2 i a).mp l
  have e := P.it.1.conditions.2.1.2 i T X it row.1
  exact e ▸ r

include h

theorem level_bound (lt : Inaccessible_d I κ) (ik : S.mem i κ) :
    ∃ b, S.mem b κ ∧ ∀ a, S.mem a B → Entry_d S i a L → S.mem a b := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨X,Y,row⟩ := P.initial h ik
  have link := P.linked row h (P.ordinal.transitive.memberSubset ik)
  obtain ⟨E,t,s,g⟩ := (P.unrestricted lt h).1 i ik X Y row.1 row.2
  obtain ⟨G,f,r⟩ := restrict_map P.z C.fn
    (show S.MemberSubset E D from fun x k => link.mem _ (t x k))
  obtain ⟨A,ran⟩ := ZF.exists_range_of_setFunction z I f.1 f.2.1
  obtain ⟨ν,n,b⟩ := SmallSet_d.image P.z P.ordinal s f.1 f.2.1 ran
  have sub : S.MemberSubset A κ := by
    intro a ha
    obtain ⟨_,u⟩ := (ran a).mp ha
    exact C.sub _ (f.output_mem_of_pairMember u)
  obtain ⟨β,k,w⟩ := regular_cut P.z lt.2.1 n sub b
  refine ⟨β,k,fun a _ l => w a ((ran a).mpr ?_)⟩
  obtain ⟨p,x,u⟩ := P.from_level C row l
  obtain ⟨q,m,pq,qp⟩ := g p x
  obtain ⟨c,_,v⟩ := f.2.2 q m
  have y := t q m
  have eq := (C.same u ((r.2 _ _).mp v).2).mpr
    ⟨(link.order _ _ x y).mpr pq,(link.order _ _ y x).mpr qp⟩
  exact ⟨q,eq.symm ▸ v⟩

theorem numbered_stages (lt : Inaccessible_d I κ) : Stages_d (S := S) κ B L := by
  refine ⟨C.sub,?_,?_,fun _ => P.level_bound h C lt⟩
  · intro a ha
    obtain ⟨p,hp,u⟩ := C.onto a ha
    obtain ⟨i,X,m,t,x⟩ := P.early lt h hp
    exact ⟨i,m,(C.levels.2 _ _).mpr ⟨m,ha,X,t,p,x,u⟩⟩
  intro j jk i ij a _ l
  obtain ⟨X,Y,x⟩ := P.initial h (P.ordinal.transitive _ jk _ ij)
  obtain ⟨T,U,y⟩ := P.initial h jk
  have link := P.linked x y ((P.ordinal.mem jk).transitive.memberSubset ij)
  obtain ⟨p,px,pa⟩ := P.from_level C x l
  exact P.on_level C jk y (link.mem _ px) pa

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
