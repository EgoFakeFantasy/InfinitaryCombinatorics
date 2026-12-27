import Formalizations.CHBracket.OrdinalStages

/-!
# The adjunction and its lifting property

These laws follow from the actual restriction and splicing operations of
the countable-support system. The lift realizes a greatest lower bound
even when a condition has many equivalent presentations by names.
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
include h

theorem cut_code (ik : S.mem i κ) (row : P.Row i X Y)
    (u : Entry_d S p a F) (x : S.mem q X) (v : Entry_d S q b F)
    (res : S.IsRestrictionOf I q p i) : Project_d (S := S) B R L i a b := by
  have o := (P.stable h).1.order
  have link := P.linked row h (P.ordinal.transitive.memberSubset ik)
  have hp := (C.bounds u).1
  refine ⟨(C.bounds v).2,P.on_level C ik row x v,
    (C.read_order o u v).mpr (link.below p q hp res),?_⟩
  intro c _ l t
  obtain ⟨r,y,w⟩ := P.from_level C row l
  exact (C.read_order o v w).mpr ((link.order _ _ x y).mpr
    (link.mono p r q r hp (link.mem _ y) res (self_restrict P.z (link.rows _ y))
      ((C.read_order o u w).mp t)))

theorem splice_code (ik : S.mem i κ) (row : P.Row i X Y)
    (u : Entry_d S p a F) (x : S.mem q X) (v : Entry_d S q b F)
    (res : S.IsRestrictionOf I q p i) {c} (l : Entry_d S i c L) (e : Entry_d S c b R) :
    ∃ d, S.mem d B ∧ Meet_d (S := S) B R a c d ∧ Project_d (S := S) B R L i d c := by
  have o := (P.stable h).1.order
  have link := P.linked row h (P.ordinal.transitive.memberSubset ik)
  have hp := (C.bounds u).1
  obtain ⟨r,y,w⟩ := P.from_level C row l
  have rq := (link.order _ _ y x).mp ((C.read_order o w v).mp e)
  obtain ⟨s,t⟩ := row_splice_exists_l S (ZFC.models_zf_l P.z) i r p
  obtain ⟨hs,sp,sr⟩ := link.splice _ _ _ _ hp res y rq t
  obtain ⟨d,hd,g⟩ := C.fn.2.2 _ hs
  have rr : S.IsRestrictionOf I r s i := ⟨(link.rows _ y).graph,row_splice_prefix_l (link.rows _ y) t⟩
  refine ⟨d,hd,⟨hd,(C.read_order o g u).mpr sp,(C.read_order o g w).mpr sr,?_⟩,
    P.cut_code h C ik row g y w rr⟩
  intro f hf fa fc
  obtain ⟨z,hz,k⟩ := C.onto _ hf
  exact (C.read_order o k g).mpr (link.splice_glb _ _ _ _ _ hp res y rq t hz
    ((C.read_order o k u).mp fa) ((C.read_order o k w).mp fc))

theorem laws (lt : Inaccessible_d I κ) : Laws_d (S := S) κ B R L := by
  refine ⟨P.numbered_order h C,P.numbered_stages h C lt,?_⟩
  intro i ik a ha
  obtain ⟨X,Y,row⟩ := P.initial h ik
  have link := P.linked row h (P.ordinal.transitive.memberSubset ik)
  obtain ⟨p,hp,u⟩ := C.onto _ ha
  obtain ⟨q,x,t⟩ := link.restrict _ hp
  obtain ⟨b,hb,v⟩ := C.fn.2.2 q (link.mem _ x)
  exact ⟨b,hb,P.cut_code h C ik row u x v t,fun _ _ => P.splice_code h C ik row u x v t⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
