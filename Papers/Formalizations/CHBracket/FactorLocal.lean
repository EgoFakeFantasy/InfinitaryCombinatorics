import Formalizations.CHBracket.FactorGrades

/-!
# Fiberwise criteria for the two internal relations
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

def lift (gen : Generic_d S B R B U₀) : S.Domain → (Ext).Domain :=
  (check_map_l J₀.start.order baseZF gen (J₀.generic_base gen)).choose

theorem checked (gen : Generic_d S B R B U₀) (c : Check_d S J₀.b m u) :
    Qval_d S B R B U₀ u (J₀.lift gen m) :=
  (check_map_l J₀.start.order baseZF gen (J₀.generic_base gen)).choose_spec.1 _ _ c

theorem full (gen : Generic_d S B R B U₀) (m : S.Domain) (a : (Ext).Domain) :
    (Ext).mem a (J₀.lift gen m) ↔ ∃ i, S.mem i m ∧ J₀.lift gen i = a :=
  (check_map_l J₀.start.order baseZF gen (J₀.generic_base gen)).choose_spec.2.1 _ _

theorem lift_inj (gen : Generic_d S B R B U₀) : Function.Injective (J₀.lift gen) :=
  (check_map_l J₀.start.order baseZF gen (J₀.generic_base gen)).choose_spec.2.2

theorem successor (gen : Generic_d S B R B U₀) (d : S.SuccessorOf n m) :
    (Ext).SuccessorOf (J₀.lift gen n) (J₀.lift gen m) :=
  image_successor_l (hEN := (ez gen).1) _ (J₀.lift_inj gen) (J₀.full gen) J₀.z.1 d

theorem duo_read (j : J₀.Duo p q r) :
    ∃ x s t u, J₀.Cell x s p ∧ J₀.Cell x t q ∧ J₀.Cell x u r := by
  obtain ⟨hp,hq,hr,x,hx,s,t,u,f,g,h,_⟩ := j
  exact ⟨x,s,t,u,⟨hx,hp,f⟩,⟨hx,hq,g⟩,⟨hx,hr,h⟩⟩

theorem duo_iff (f : J₀.Cell x s p) (g : J₀.Cell x t q) (h : J₀.Cell x u r) :
    J₀.Duo p q r ↔ ∀ U, ∀ gen : Generic_d S B R B U, U x →
      ∀ a b c : (J₀.extension U).Domain, Qval_d S B R B U s a → Qval_d S B R B U t b →
        Qval_d S B R B U u c → Canonical_d (pairing (ez gen)) a b c := by
  have test := J₀.force_iff canonical f.pre f.name g.name h.name
  constructor
  · rintro ⟨_,_,_,y,hy,v,w,z,d,e,k,j⟩ U gen gx a b c va vb vc
    obtain ⟨rfl,rfl⟩ := f.unique ⟨hy,f.row,d⟩
    obtain rfl := (g.unique ⟨hy,g.row,e⟩).2
    obtain rfl := (h.unique ⟨hy,h.row,k⟩).2
    exact (canonical_iff (ez gen) _ _).mp (test.mp j U gen gx _ _ _ va vb vc)
  intro j
  refine ⟨f.row,g.row,h.row,x,f.pre,s,t,u,f.app,g.app,h.app,test.mpr ?_⟩
  intro U gen gx a b c va vb vc
  exact (canonical_iff (ez gen) _ _).mpr (j U gen gx a b c va vb vc)

theorem guard_iff (f : J₀.Cell x s p) (g : J₀.Cell y t q) :
    J₀.Guard m p q ↔ Entry_d S q p V ∧ ∀ U, ∀ gen : Generic_d S B R B U, U y →
      ∀ a b : (J₀.extension U).Domain, Qval_d S B R B U s a → Qval_d S B R B U t b →
        Retain_d (pairing (ez gen)) (J₀.lift gen m) a b := by
  obtain ⟨u,c,nu,uniq⟩ := zf_check_l S baseZF J₀.start.base m
  have test := J₀.force_iff retain g.pre nu f.name g.name
  constructor
  · rintro ⟨_,_,e,x',hx,y',hy,s',t',v,d,k,l,j⟩
    obtain ⟨rfl,rfl⟩ := f.unique ⟨hx,f.row,d⟩
    obtain ⟨rfl,rfl⟩ := g.unique ⟨hy,g.row,k⟩
    obtain rfl := uniq _ l
    refine ⟨e,?_⟩
    intro U gen gy a b va vb
    exact (retain_iff (ez gen) _ _).mp (test.mp j U gen gy _ _ _ (J₀.checked gen c) va vb)
  rintro ⟨e,j⟩
  refine ⟨f.row,g.row,e,x,f.pre,y,g.pre,s,t,u,f.app,g.app,c,test.mpr ?_⟩
  intro U gen gy i a b vi va vb
  obtain rfl := qval_unique_l vi (J₀.checked gen c)
  exact (retain_iff (ez gen) _ _).mpr (j U gen gy a b va vb)

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
