import Formalizations.CHBracket.OrdinalPresentation

/-!
# The generic on the ordinal presentation

The image filter meets every internal dense set, including sets
that are only dense below one of its members. Conditions equivalent
to a member of the filter already belong to it.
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

namespace Presentation
variable {κ D V G B R L F p q r a b c : S.Domain}
variable {U : S.Domain → Prop}

def Image (F : S.Domain) (U : S.Domain → Prop) (a : S.Domain) :=
  ∃ p, U p ∧ Entry_d S p a F

include Z in
theoremₛ preimage (D F A : S.Domain) :
    ∃ X, ∀ p, S.mem p X ↔ S.mem p D ∧ ∃ a, S.mem a A ∧ Entry_d S p a F := by
  obtainₛ X, t := ⟪p ∈ D | ∃ a ∈ A, entry_sat_l(p,a,F)⟫
  exact ⟨X,t⟩

variable {z : S.Models ZFC} (C : Presentation (pairing z) κ D V G B R L F)
    (O : Cond_order_d S D V D) (g : Generic_d S D V D U)
include C O

theorem ordered : Cond_order_d S B R B := by
  constructor
  · intro a m
    obtain ⟨p,l,t⟩ := C.onto a m
    exact (C.read_order O t t).mpr (O.refl _ l)
  · intro a b c i j k l m
    obtain ⟨p,h,u⟩ := C.onto a i
    obtain ⟨q,w,v⟩ := C.onto b j
    obtain ⟨r,s,t⟩ := C.onto c k
    exact (C.read_order O u t).mpr (O.trans _ _ _ h w s
      ((C.read_order O u v).mp l) ((C.read_order O v t).mp m))
  intro a _ r
  exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) B
    (((C.order.2 _ _).mp r).2.1)).elim

include g

omit O in
theorem reflects (t : Entry_d S p a F) : Image F U a ↔ U p := by
  refine ⟨?_,fun u => ⟨p,u,t⟩⟩
  rintro ⟨q,h,l⟩
  exact g.upward q p h (C.bounds t).1 ((C.same l t).mp rfl).1

theorem generic : Generic_d S B R B (Image F U) := by
  have ne {a} (m : S.mem a B) : a ≠ B := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) _ m
  constructor
  · rintro _ ⟨_,_,l⟩
    exact ⟨(C.bounds l).2,ne (C.bounds l).2⟩
  · obtain ⟨p,h⟩ := g.inhabited
    obtain ⟨a,_,t⟩ := C.fn.2.2 _ (g.proper _ h).1
    exact ⟨a,p,h,t⟩
  · rintro a b ⟨p,h,l⟩ m e
    obtain ⟨q,t,u⟩ := C.onto _ m
    exact ⟨q,g.upward _ _ h t ((C.read_order O l u).mp e),u⟩
  · rintro a b ⟨p,h,l⟩ ⟨q,t,u⟩
    obtain ⟨r,w,rp,rq⟩ := g.directed p q h t
    obtain ⟨c,_,v⟩ := C.fn.2.2 _ (g.proper _ w).1
    exact ⟨c,⟨r,w,v⟩,(C.read_order O v l).mpr rp,(C.read_order O v u).mpr rq⟩
  rintro a ⟨p,h,l⟩ A dense
  obtain ⟨X,t⟩ := preimage z D F A
  obtain ⟨q,w,x⟩ := g.meets _ h X (by
    intro q e
    obtain ⟨b,k,v⟩ := C.fn.2.2 _ e.1
    obtain ⟨c,m,b'⟩ := dense b ⟨k,ne k,(C.read_order O v l).mpr e.2.2⟩
    obtain ⟨r,f,u⟩ := C.onto _ m.1
    have nr : r ≠ D := fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) D (eq ▸ f)
    exact ⟨r,⟨f,nr,(C.read_order O u v).mp m.2.2⟩,(t _).mpr ⟨f,c,b',u⟩⟩)
  obtain ⟨_,b,i,v⟩ := (t _).mp x
  exact ⟨b,⟨q,w,v⟩,i⟩

end Presentation
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
