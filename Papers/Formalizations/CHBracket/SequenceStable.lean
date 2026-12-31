import Formalizations.CHBracket.SequenceValues
import Formalizations.CHBracket.FactorTests
import Formalizations.CHBracket.TreeStable

/-!
# Eventual preservation in all fibers of a common prefix

Every natural number of a prefix extension is a checked natural.
Consequently stabilization in the original row covers every grade
needed by fusion in that extension.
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
variable {Q₀ T₀ F₀ : (J₀.extension U₀).Domain}
variable {gen : Generic_d S B R B U₀}

def Stays (F i m p : S.Domain) :=
  ∀ j q, S.mem i j → Entry_d S j q F → J₀.Guard m p q

def Stable (w F : S.Domain) :=
  ∀ m, S.mem m w → ∃ i p, Entry_d S i p F ∧ J₀.Stays F i m p

theorem lift_omega (hw : S.IsOmega w) (gen : Generic_d S B R B U₀) :
    (Ext).IsOmega (J₀.lift gen w) :=
  image_omega_l (hEN := (ez gen).1) _ (J₀.lift_inj gen) (J₀.full gen) baseZF
    (internal_foundation_l J₀.start.order baseZF gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l (ez gen))) T _)



namespace Read
variable (d₀ : J₀.Read F gen F₀)
include d₀
variable {W₀ X₀ L₀ : (J₀.extension U₀).Domain}

theorem stays (l : J₀.BelowRows w F y) (gy : U₀ y) (hw : (Ext).IsOmega W₀)
    (hi : Entry_d S i p F) (f : J₀.Cell x s p) {a : (Ext).Domain}
    (vs : Qval_d S B R B U₀ s a) (h : J₀.Stays F i m p)
    (ord : BinaryTree.Order (pairing (ez gen)) W₀ X₀ L₀ Q₀ T₀ false)
    (vQ : Qval_d S B R B U₀ J₀.A Q₀)
    {j b : (Ext).Domain} (ij : (Ext).mem (J₀.lift gen i) j) (jb : Entry_d Ext j b F₀) :
    Keeps_d (pairing (ez gen)) W₀ X₀ (J₀.lift gen m) a b := by
  obtain ⟨k,q,z,t,e,g,rfl,vt⟩ := (d₀.eval _ _).mp jb
  have ik := (image_member_l _ (J₀.lift_inj gen) (J₀.full gen)).mp ij
  have gz := gen.upward _ _ gy g.pre (l.below _ _ _ _ e g)
  have fp := ((ord.cond _).mp (f.member gen (d₀.valued l gy hi f).1 vQ vs)).1
  exact (retain_at (ez gen) hw fp).mp
    (((J₀.guard_iff f g).mp (h k q ik e)).2 _ gen gz _ _ vs vt)

theorem fuse (l : J₀.BelowRows w F y) (gy : U₀ y) (hw : S.IsOmega w)
    (sacks : J₀.SacksFiber) (stable : J₀.Stable w F)
    (vQ : Qval_d S B R B U₀ J₀.A Q₀) (vT : Qval_d S B R B U₀ J₀.T T₀) :
    ∃ a, (Ext).mem a Q₀ ∧ (∀ z, (Ext).mem z a ↔ ∀ j b, Entry_d Ext j b F₀ → (Ext).mem z b) ∧
      ∀ i p x s, Entry_d S i p F → J₀.Cell x s p →
        ∀ b, Qval_d S B R B U₀ s b → ∀ m, J₀.Stays F i m p →
          Retain_d (pairing (ez gen)) (J₀.lift gen m) b a := by
  obtain ⟨W,X,L,omega,o⟩ := sacks _ gen _ _ vQ vT
  have eW := Structure.IsOmega.eq_l (ez gen).1 omega (J₀.lift_omega hw gen)
  subst W
  have stable' : ∀ m, (Ext).mem m (J₀.lift gen w) → ∃ i p, Entry_d Ext i p F₀ ∧
      ∀ j q, (Ext).mem i j → Entry_d Ext j q F₀ → Keeps_d (pairing (ez gen))
        (J₀.lift gen w) X m p q := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := (J₀.full gen w _).mp hm
    obtain ⟨i,p,e,h⟩ := stable _ hn
    obtain ⟨x,s,f⟩ := J₀.read (l.fn.output_mem_of_pairMember e)
    obtain ⟨_,b,v,k⟩ := d₀.valued l gy e f
    exact ⟨_,_,k,fun _ _ => d₀.stays J₀ l gy omega e f v h o vQ⟩
  obtain ⟨a,ma,eq,live⟩ := Protected.sequence (ez gen) omega o
    (d₀.sequence l gy vQ) (fun _ _ _ _ ij e h =>
      ((o.edge _ _).mp (d₀.descending l gy vT ij e h)).2.2) stable'
  refine ⟨a,ma,eq,?_⟩
  intro i p x s e f b vb m h
  exact ⟨_,_,omega,((o.cond _).mp ma).1.1,
    live _ _ _ (d₀.at_index e f vb) (fun _ _ => d₀.stays J₀ l gy omega e f vb h o vQ)⟩

end Read
end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
