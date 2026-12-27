import Formalizations.CHBracket.FactorEquality

/-!
# Preorder and transport laws for a protected successor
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

theorem guard_of_eq (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell y t q)
    (qp : Entry_d S q p V)
    (ok : ∀ U, Generic_d S B R B U → U y → ∀ a b,
      Qval_d S B R B U s a → Qval_d S B R B U t b → a = b) : J₀.Guard m p q := by
  refine (J₀.guard_iff f g).mpr ⟨qp,?_⟩
  intro U gen gy a b va vb
  obtain rfl := ok U gen gy _ _ va vb
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  exact ⟨w,X,hw,((o.cond _).mp (g.member gen gy vQ vb)).1.1,Protected.refl ..⟩

theorem guard_equiv (sacks : J₀.SacksFiber) (hp : S.mem p D) (hq : S.mem q D)
    (qp : Entry_d S q p V) (pq : Entry_d S p q V) : J₀.Guard m p q := by
  obtain ⟨x,s,f⟩ := J₀.read hp
  obtain ⟨y,t,g⟩ := J₀.read hq
  exact J₀.guard_of_eq sacks f g qp fun _ gen gy _ _ vs vt =>
    (J₀.value_eq sacks g f qp pq gen gy vt vs).symm

theorem guard_refl (sacks : J₀.SacksFiber) (hp : S.mem p D) : J₀.Guard m p p :=
  J₀.guard_equiv sacks hp hp (J₀.finish.refl _ hp) (J₀.finish.refl _ hp)

theorem guard_zero (sacks : J₀.SacksFiber) (hp : S.mem p D) (hq : S.mem q D)
    (emp : ∀ i, ¬ S.mem i m) (qp : Entry_d S q p V) : J₀.Guard m p q := by
  obtain ⟨x,s,f⟩ := J₀.read hp
  obtain ⟨y,t,g⟩ := J₀.read hq
  refine (J₀.guard_iff f g).mpr ⟨qp,?_⟩
  intro U gen gy a b va vb
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  have sub := ((o.edge _ _).mp (g.le f qp gen gy vT vb va)).2.2
  refine ⟨w,X,hw,((o.cond _).mp (g.member gen gy vQ vb)).1.1,Protected.zero _ _ _ ?_ sub⟩
  intro i hi
  obtain ⟨j,hj,_⟩ := (J₀.full gen _ _).mp hi
  exact emp _ hj

theorem guard_weaken (l : S.MemberSubset m n) (d : J₀.Guard n p q) : J₀.Guard m p q := by
  obtain ⟨x,s,f⟩ := J₀.read d.1
  obtain ⟨y,t,g⟩ := J₀.read d.2.1
  obtain ⟨qp,k⟩ := (J₀.guard_iff f g).mp d
  refine (J₀.guard_iff f g).mpr ⟨qp,?_⟩
  intro U gen gy a b va vb
  obtain ⟨w,X,hw,h,i⟩ := k U gen gy a b va vb
  refine ⟨w,X,hw,h,Protected.weaken ?_ i⟩
  intro j hj
  obtain ⟨v,hv,e⟩ := (J₀.full gen _ _).mp hj
  exact (J₀.full gen _ _).mpr ⟨v,l _ hv,e⟩

theorem guard_trans (d : J₀.Guard m p q) (e : J₀.Guard m q r) : J₀.Guard m p r := by
  obtain ⟨x,s,f⟩ := J₀.read d.1
  obtain ⟨y,t,g⟩ := J₀.read e.1
  obtain ⟨z,u,h⟩ := J₀.read e.2.1
  obtain ⟨qp,l⟩ := (J₀.guard_iff f g).mp d
  obtain ⟨rq,k⟩ := (J₀.guard_iff g h).mp e
  refine (J₀.guard_iff f h).mpr ⟨J₀.finish.trans _ _ _ h.row g.row f.row rq qp,?_⟩
  intro U gen gz a c va vc
  have gy := gen.upward _ _ gz g.pre ((h.order g).mp rq).1
  obtain ⟨b,vb⟩ := name_value_l (R := R) (z := B) (U := U) g.name
  obtain ⟨w,X,hw,i,j⟩ := l U gen gy a b va vb
  obtain ⟨w',Y,hw',i',j'⟩ := k U gen gz b c vb vc
  obtain rfl := Structure.IsOmega.eq_l (ez gen).1 hw hw'
  obtain rfl := BinaryTree.two_unique (ez gen) i i'
  exact ⟨w,X,hw,i,Protected.trans j j'⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
