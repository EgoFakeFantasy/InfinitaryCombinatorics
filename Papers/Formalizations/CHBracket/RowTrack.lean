import Formalizations.CHBracket.RowLine
import Formalizations.CHBracket.RowCatalog

/-!
# The initial part of the amalgamation recursion

All choices are made in the given model. A partial track has the model's
actual ordinal as its domain and strictly coherent restrictions.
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
variable {P : Run S κ}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

structure Kit (P : Run S κ) (B R D V K α a b u p q : S.Domain) : Prop where
  base : P.Row α B R
  last : P.Row κ D V
  fork : Fork B R a b u
  left : S.mem p D
  right : S.mem q D
  ap : S.IsRestrictionOf (pairing P.z) a p α
  bq : S.IsRestrictionOf (pairing P.z) b q α
  small : S.CardinalLessOrEqual (pairing P.z) K P.ω
  ku : Within_d (S := S) K u
  kp' : Within_d (S := S) K p
  kq : Within_d (S := S) K q

structure Track (P : Run S κ) (D V K α a b u p q i G : S.Domain) : Prop where
  fn : S.IsSetFunction (pairing P.z) G
  dom : S.IsDomainOf (pairing P.z) i G
  line : ∀ j r, Entry_d S j r G → Line_d (pairing P.z) P.F K D V α a b u p q j r
  runs : ∀ j k x y, S.mem j k → Entry_d S j x G → Entry_d S k y G →
    S.IsRestrictionOf (pairing P.z) x y j

theorem bound (r : P.Row i C T) : S.MemberSubset i κ := by
  rcases (P.next i).mp (P.index r) with hi | hi
  · exact P.ordinal.transitive.memberSubset hi
  · exact fun j hj => (hi j).mp hj

theorem final_link (r : P.Row i C T) (d : P.Row κ D V) : Row_link_d I i C T D V :=
  P.linked r d (bound r)

theorem Track.has (g : Track P D V K α a b u p q i G) (r : P.Row j C T)
    (e : Entry_d S j x G) : S.mem x C := by
  obtain ⟨X,_,_,h,hx,_⟩ := g.line _ _ e
  exact (P.it.1.conditions.2.1.2 _ _ _ h r.1) ▸ hx

theorem Track.prior (g : Track P D V K α a b u p q i G) (e : Entry_d S j x G) :
    S.mem j i := (g.dom _).mpr ⟨x,e⟩

namespace Kit
variable (h : Kit P B R D V K α a b u p q)
include h

theorem start (r : P.Row i C T) (le : S.MemberSubset i α) (g : Track P D V K α a b u p q i G) :
    ∃ z, Line_d I P.F K D V α a b u p q i z ∧
      ∀ j x, Entry_d S j x G → S.IsRestrictionOf I x z j := by
  have l := final_link r h.last
  have m := final_link h.base h.last
  have o := (P.stable h.last).1.order
  have hu := m.mem _ h.fork.root
  obtain ⟨z,hz,zu⟩ := l.restrict _ hu
  obtain ⟨x,hx,xp⟩ := l.restrict _ h.left
  obtain ⟨y,hy,yq⟩ := l.restrict _ h.right
  have f := first_arm P.z l o (m.mem _ h.fork.left) hu
    ((m.order _ _ h.fork.left h.fork.root).mpr h.fork.le) hx hz (h.ap.trans xp le) zu
  have e := first_arm P.z l o (m.mem _ h.fork.right) hu
    ((m.order _ _ h.fork.right h.fork.root).mpr h.fork.ge) hy hz (h.bq.trans yq le) zu
  refine ⟨z,⟨C,x,y,r.1,hz,fun _ _ t => h.ku _ _ (((zu.2 _ _).mp t).2),
    xp,yq,f,e,fun _ => zu⟩,?_⟩
  intro j v w
  have ji := (P.it.1.conditions.1.mem (P.index r)).transitive.memberSubset (g.prior w)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,t⟩ := g.line _ _ w
  exact zu.trans (t (fun _ d => le _ (ji _ d))) ji

end Kit
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
