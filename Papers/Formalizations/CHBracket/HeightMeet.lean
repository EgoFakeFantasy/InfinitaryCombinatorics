import Formalizations.CHBracket.HeightBound

/-!
# A common prefix forcing the height of the parent

Suppose a tall condition meets both canonical children below the
same initial-segment condition. In any generic through that prefix
the intersections give two perfect subtrees of the tall tree.
The parent therefore satisfies the same height bound.

Haoxuan Ye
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

theorem tall_below (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (e : J₀.Duo p q r)
    (hq : J₀.Cell y t q') (hr : J₀.Cell z u r')
    (l : Entry_d S q' q V) (m : Entry_d S r' r V)
    (l' : Entry_d S q' p' V) (m' : Entry_d S r' p' V) (d : J₀.Rank n p')
    (ha : S.mem a B) (ay : Entry_d S a y R) (az : Entry_d S a z R) :
    J₀.TallAt n a s := by
  obtain ⟨_,_,v,w,f',g,h⟩ := J₀.duo_read e
  obtain ⟨rfl,rfl⟩ := f.unique f'
  obtain ⟨b,i,k'⟩ := J₀.read d.1
  apply (J₀.tallAt_iff ha f.name).mpr
  intro U gen ga P₀ vp
  have gy := gen.upward _ _ ga hq.pre ay
  have gz := gen.upward _ _ ga hr.pre az
  have gb := gen.upward _ _ gy k'.pre ((hq.order k').mp l').1
  have gx := gen.upward _ _ gy f.pre ((hq.order g).mp l).1
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨W,X,L,omega,o⟩ := sacks _ gen _ _ vQ vT
  obtain ⟨P₁,vp'⟩ := name_value_l (R := R) (z := B) (U := U) k'.name
  obtain ⟨Q₀,vv⟩ := name_value_l (R := R) (z := B) (U := U) g.name
  obtain ⟨R₀,vw⟩ := name_value_l (R := R) (z := B) (U := U) h.name
  obtain ⟨Q₁,vt⟩ := name_value_l (R := R) (z := B) (U := U) hq.name
  obtain ⟨R₁,vu⟩ := name_value_l (R := R) (z := B) (U := U) hr.name
  have hp := ((o.cond _).mp (f.member gen gx vQ vp)).1
  have hp' := ((o.cond _).mp (k'.member gen gb vQ vp')).1
  have hq' := ((o.cond _).mp (hq.member gen gy vQ vt)).1
  have hr' := ((o.cond _).mp (hr.member gen gz vQ vu)).1
  have pair := (canonical_at (ez gen) omega hp).mp
    ((J₀.duo_iff f g h).mp e U gen gx _ _ _ vp vv vw)
  exact (tall_at (ez gen) omega hp).mpr (high_meet (ez gen) omega hp hq' hr' pair
    ((o.edge _ _).mp (hq.le g l gen gy vT vt vv)).2.2
    ((o.edge _ _).mp (hr.le h m gen gz vT vu vw)).2.2
    ((o.edge _ _).mp (hq.le k' l' gen gy vT vt vp')).2.2
    ((o.edge _ _).mp (hr.le k' m' gen gz vT vu vp')).2.2
    ((tall_at (ez gen) omega hp').mp ((J₀.rank_iff k').mp d U gen gb _ vp')))

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
