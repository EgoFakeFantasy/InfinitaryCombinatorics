import Formalizations.CHBracket.FactorWeaken

/-!
# Descending from a protected condition to its two children

The reference and the refinement can have different prefixes.
Only generics containing the stronger prefix enter the argument.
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
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z

theorem guard_intro (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell y t q)
    (yx : Entry_d S y x R)
    (ok : ∀ U, ∀ gen : Generic_d S B R B U, U y →
      ∀ a b : (J₀.extension U).Domain, Qval_d S B R B U s a → Qval_d S B R B U t b →
        Retain_d (pairing (ez gen)) (J₀.lift gen m) a b) : J₀.Guard m p q := by
  refine (J₀.guard_iff f g).mpr ⟨g.test f yx ?_,ok⟩
  intro U gen gy T' b a vT vb va
  obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  have gx := gen.upward _ _ gy f.pre yx
  have ha := f.member gen gx vQ va
  exact (o.edge _ _).mpr ⟨g.member gen gy vQ vb,ha,
    ((retain_at (ez gen) hw ((o.cond _).mp ha).1).mp (ok U gen gy _ _ va vb)).1⟩

theorem guard_descend (sacks : J₀.SacksFiber) (d : S.SuccessorOf n m)
    (l : J₀.Duo p q r) (k : J₀.Duo p' q' r') (h : J₀.Guard n p p') :
    J₀.Guard m q q' ∧ J₀.Guard m r r' := by
  obtain ⟨x,s,t,u,f,g,v⟩ := J₀.duo_read l
  obtain ⟨y,i,j,z,f',g',v'⟩ := J₀.duo_read k
  obtain ⟨pp,ok⟩ := (J₀.guard_iff f f').mp h
  have yx := ((f'.order f).mp pp).1
  have both : ∀ U, ∀ gen : Generic_d S B R B U, U y →
      ∀ b c e a : (J₀.extension U).Domain,
        Qval_d S B R B U t b → Qval_d S B R B U u c →
        Qval_d S B R B U j e → Qval_d S B R B U z a →
        Retain_d (pairing (ez gen)) (J₀.lift gen m) b e ∧
        Retain_d (pairing (ez gen)) (J₀.lift gen m) c a := by
    intro U gen gy b c e a vt vu vj vz
    have gx := gen.upward _ _ gy f.pre yx
    obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
    obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
    obtain ⟨a₀,vs⟩ := name_value_l (R := R) (z := B) (U := U) f.name
    obtain ⟨a₁,vi⟩ := name_value_l (R := R) (z := B) (U := U) f'.name
    have hp := ((o.cond _).mp (f.member gen gx vQ vs)).1
    have hp' := ((o.cond _).mp (f'.member gen gy vQ vi)).1
    have left := (canonical_at (ez gen) hw hp).mp
      ((J₀.duo_iff f g v).mp l U gen gx _ _ _ vs vt vu)
    have right := (canonical_at (ez gen) hw hp').mp
      ((J₀.duo_iff f' g' v').mp k U gen gy _ _ _ vi vj vz)
    have pair := descend (ez gen) hw hp hp' (J₀.successor gen d) left right
      ((retain_at (ez gen) hw hp).mp (ok U gen gy _ _ vs vi))
    exact ⟨⟨w,X,hw,hp.1,pair.1⟩,⟨w,X,hw,hp.1,pair.2⟩⟩
  refine ⟨J₀.guard_intro sacks g g' yx ?_,J₀.guard_intro sacks v v' yx ?_⟩
  · intro U gen gy b e vt vj
    obtain ⟨c,vu⟩ := name_value_l (R := R) (z := B) (U := U) v.name
    obtain ⟨a,vz⟩ := name_value_l (R := R) (z := B) (U := U) v'.name
    exact (both U gen gy _ _ _ _ vt vu vj vz).1
  intro U gen gy c a vu vz
  obtain ⟨b,vt⟩ := name_value_l (R := R) (z := B) (U := U) g.name
  obtain ⟨e,vj⟩ := name_value_l (R := R) (z := B) (U := U) g'.name
  exact (both U gen gy _ _ _ _ vt vu vj vz).2

theorem duo_mono (sacks : J₀.SacksFiber) (l : J₀.Duo p q r) (k : J₀.Duo p' q' r')
    (pp : Entry_d S p p' V) (pp' : Entry_d S p' p V) :
    Entry_d S q' q V ∧ Entry_d S r' r V := by
  obtain ⟨n,d⟩ := KP.exists_successor (ZF.modelsKP baseZF) p
  have pair := J₀.guard_descend sacks d l k (J₀.guard_equiv sacks l.1 k.1 pp' pp)
  exact ⟨pair.1.2.2.1,pair.2.2.2.1⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
