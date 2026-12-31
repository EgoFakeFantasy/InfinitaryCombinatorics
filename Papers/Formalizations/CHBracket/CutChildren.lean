import Formalizations.CHBracket.CutFan
import Formalizations.CHBracket.CutAssignments

/-!
# Projecting every member of a finite family

The graph of the already labelled children can be partial away from
the children of the current node. The projected values are internal
and form an internally finite set.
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

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W A X Y F G H d e r : S.Domain}

variable {N : S.Domain}

theorem children (c : Q.Closed Y) (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w N)
    (k : S.mem i J)
    (given : ∀ y, S.mem y N → ∃ V, Rd_entry_d y V F ∧
      (∀ W, Rd_entry_d y W F → W = V) ∧ ∃ j e, π.Hit Y j e V ∧ P.Cut i e d) :
    ∃ X, Finite_d (pairing P.z) w X ∧
      (∀ V, S.mem V X → π.Hit Y i d V) ∧
      ∀ y, S.mem y N → ∃ V, Rd_entry_d y V F ∧ ∃ W, S.mem W X ∧ Q.Pr i V W := by
  have Z := P.zf
  let B := Q.B
  let R := Q.R
  let L := Q.L
  let I := kp_pair_l P.kp
  obtainₛ X, x, G, fn, g := ⟪y ∈ N ↦ W | ∃ V, rd_entry0_sat_l(y,V,F) ∧
    W ⊆ B ∧ projection_sat_l(B,R,L,i,V,W)⟫ using I
  case total =>
    intro y m'
    obtain ⟨V,t,_,_,_,v,r⟩ := given y m'
    obtain ⟨W,b,_⟩ := π.projection_hit c k v r
    exact ⟨W,V,t,b⟩
  case unique =>
    rintro y m' A C ⟨D,h,u⟩ ⟨E,l,v⟩
    obtain ⟨V,_,p,_,_,o,_⟩ := given y m'
    have e := p _ h
    have f := p _ l
    subst D E
    exact Q.pr_unique k o.2.1 u v
  have onto : S.IsSetSurjectiveOnto I G N X := by
    intro W t
    obtain ⟨y,l,h⟩ := (x _).mp t
    exact ⟨y,l,(g _ _).mpr ⟨l,h⟩⟩
  refine ⟨X,ZF.finite_image_l I Z hw fin fn onto,?_,?_⟩
  · intro W t
    obtain ⟨y,l,V,b,q⟩ := (x _).mp t
    obtain ⟨A,_,r,_,_,u,h⟩ := given y l
    have eq := r _ b
    subst V
    obtain ⟨D,w,v⟩ := π.projection_hit c k u h
    exact Q.pr_unique k u.2.1 w q ▸ v
  intro y l
  obtain ⟨W,t,r⟩ := fn.2.2 _ l
  obtain ⟨_,V,p,u⟩ := (g _ _).mp r
  exact ⟨V,p,W,t,u⟩

theorem family_step (c : Q.Closed Y) (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w N)
    (k : S.mem i J) (l : P.Level i d) (a : π.Hit Y i d A)
    (given : ∀ y, S.mem y N → ∃ V, Rd_entry_d y V F ∧
      (∀ W, Rd_entry_d y W F → W = V) ∧ ∃ j e, π.Hit Y j e V ∧ P.Cut i e d) :
    ∃ U, π.Refines Y i d A U ∧ ∀ y, S.mem y N → ∃ V, Rd_entry_d y V F ∧
      Backward.Continuation_d (S := S) Q.B Q.R Q.L i U V := by
  obtain ⟨X,s,g,h⟩ := π.children c hw fin k given
  obtain ⟨U,u,t⟩ := π.fan c hw s k l a g
  refine ⟨U,u,fun y e => ?_⟩
  obtain ⟨V,p,W,m',b⟩ := h y e
  exact ⟨V,p,W,b.1,b.2,t _ m'⟩

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
