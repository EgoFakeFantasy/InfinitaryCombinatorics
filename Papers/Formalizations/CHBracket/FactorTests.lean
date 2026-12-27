import Formalizations.CHBracket.FactorWitness

/-!
# Incompatibility and the Sacks hypothesis at a successor

The fiber test for incompatibility is two-sided. For the backward
direction a hypothetical common extension supplies its own prefix
through which to take a generic.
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

def SacksFiber :=
  ∀ U, ∀ gen : Generic_d S B R B U, ∀ Q' T',
    Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
      ∃ w X L, (J₀.extension U).IsOmega w ∧
        BinaryTree.Order (pairing (preserves_zfc_l J₀.start.order J₀.z
          gen)) w X L Q' T' false

theorem fiber_names (U : S.Domain → Prop) : ∃ Q' T',
    Qval_d S B R B U J₀.A Q' ∧ Qval_d S B R B U J₀.T T' := by
  obtain ⟨Q,vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
  obtain ⟨T,vT⟩ := name_value_l (R := R) (z := B) (U := U) J₀.name
  exact ⟨Q,T,vQ,vT⟩

namespace Cell
variable {J₀ : Transition S γ B R D V}
variable (d₀ : J₀.Cell x s p) (d₁ : J₀.Cell x t q)
include d₀ d₁

theorem apart (ap : Apart_d (S := S) D V p q) (gen : Generic_d S B R B U₀) (gx : U₀ x)
    {Q' T' a' b' : (J₀.extension U₀).Domain} (vQ : Qval_d S B R B U₀ J₀.A Q')
    (vT : Qval_d S B R B U₀ J₀.T T') (vs : Qval_d S B R B U₀ s a')
    (vt : Qval_d S B R B U₀ t b') :
    Apart_d (S := J₀.extension U₀) Q' T' a' b' := by
  intro v hv va vb
  obtain ⟨r,hr,rp,rq⟩ := d₀.common d₁ gen gx gx vQ vT vs vt hv va vb
  exact ap _ hr rp rq

theorem apart_of_values (ok : ∀ U, Generic_d S B R B U → U x →
    ∀ Q' T' a' b', Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
      Qval_d S B R B U s a' → Qval_d S B R B U t b' →
      Apart_d (S := J₀.extension U) Q' T' a' b') : Apart_d (S := S) D V p q := by
  intro r hr rp rq
  obtain ⟨y,v,d⟩ := J₀.read hr
  obtain ⟨U,gen,gy⟩ := J₀.through d.pre
  have gx := gen.upward _ _ gy d₀.pre (((d.order d₀).mp rp).1)
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨a',vs⟩ := name_value_l (R := R) (z := B) (U := U) d₀.name
  obtain ⟨b',vt⟩ := name_value_l (R := R) (z := B) (U := U) d₁.name
  obtain ⟨c',vv⟩ := name_value_l (R := R) (z := B) (U := U) d.name
  exact ok _ gen gx _ _ _ _ vQ vT vs vt c' (d.member gen gy vQ vv)
    (d.le d₀ rp gen gy vT vv vs) (d.le d₁ rq gen gy vT vv vt)

end Cell
end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
