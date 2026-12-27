import Formalizations.CHBracket.FactorCell

/-!
# Testing a successor row in generic fibers

A common refinement in a fiber gives a genuine common refinement in the
row. Conversely an inequality in every fiber containing the stronger
prefix gives the actual inequality in the row.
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
variable {J₀ : Transition S γ B R D V}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀

namespace Cell
variable (d₀ : J₀.Cell x s p)
include d₀

theorem member (gen : Generic_d S B R B U₀) (gx : U₀ x) {Q' a' : (Ext).Domain}
    (vQ : Qval_d S B R B U₀ J₀.A Q') (vs : Qval_d S B R B U₀ s a') : (Ext).mem a' Q' := by
  obtain ⟨i,hi,e⟩ := d₀.info.2.2
  exact (two_step_fiber_l J₀.start.order baseZF gen J₀.two (J₀.generic_base gen) vQ _).mpr
    ⟨i,x,s,hi,gx,e,vs⟩

theorem le (d₁ : J₀.Cell y t q) (v : Entry_d S p q V)
    (gen : Generic_d S B R B U₀) (gx : U₀ x) {T' a' b' : (Ext).Domain}
    (vT : Qval_d S B R B U₀ J₀.T T') (vs : Qval_d S B R B U₀ s a')
    (vt : Qval_d S B R B U₀ t b') : Entry_d Ext a' b' T' :=
  (rel_force_truth_l J₀.start.order baseZF gen vs vt vT).mp ⟨x,gx,((d₀.order d₁).mp v).2⟩

theorem test (d₁ : J₀.Cell y t q) (xy : Entry_d S x y R)
    (valid : ∀ U₀, Generic_d S B R B U₀ → U₀ x →
      ∀ T' a' b', Qval_d S B R B U₀ J₀.T T' → Qval_d S B R B U₀ s a' →
        Qval_d S B R B U₀ t b' → Entry_d (J₀.extension U₀) a' b' T') :
    Entry_d S p q V := by
  obtain ⟨e,onto⟩ := J₀.count
  let ρ := rel_env_l S J₀.T s t
  have names : ∀ i, Name_d S B (ρ.bound i) := Fin.cases d₁.name (Fin.cases d₀.name (fun _ => J₀.name))
  refine (d₀.order d₁).mpr ⟨xy,?_⟩
  apply forces_countable_l J₀.start.order baseZF e onto (entry_m (.bound 1) (.bound 0) (.bound 2))
    (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ names d₀.pre (J₀.nonzero d₀.pre)
  intro U gen gx η v
  exact (entry_sat_l _ (extension_ext_l J₀.start.order baseZF gen) η (.bound 1) (.bound 0) (.bound 2)).mpr
    (valid U gen gx _ _ _ (v 2) (v 1) (v 0))

theorem common (d₁ : J₀.Cell y t q) (gen : Generic_d S B R B U₀)
    (gx : U₀ x) (gy : U₀ y) {Q' T' a' b' v : (Ext).Domain}
    (vQ : Qval_d S B R B U₀ J₀.A Q') (vT : Qval_d S B R B U₀ J₀.T T')
    (vs : Qval_d S B R B U₀ s a') (vt : Qval_d S B R B U₀ t b')
    (hv : (Ext).mem v Q') (va : Entry_d Ext v a' T') (vb : Entry_d Ext v b' T') :
    ∃ r, S.mem r D ∧ Entry_d S r p V ∧ Entry_d S r q V := by
  obtain ⟨i,hi,e⟩ := d₀.info.2.2
  obtain ⟨j,hj,f⟩ := d₁.info.2.2
  have m := row_repr_order_l baseZF J₀.two J₀.start.rows J₀.code J₀.finish
  obtain ⟨k,z,g,h,_,_,ki,kj⟩ := two_step_common_l J₀.start.order baseZF gen J₀.two m vQ vT
    hi hj e f gx gy vs vt hv va vb
  obtain ⟨r,app⟩ := row_append_exists_l S (ZF.modelsKP baseZF) γ J₀.t z g
  have c : Row_code_d S γ J₀.t k r := ⟨z,g,h,app⟩
  exact ⟨r,(J₀.code.conditions _).mpr ⟨k,ki.1,c⟩,
    (J₀.code.relation _ _).mpr ⟨k,i,ki.1,hi,c,⟨x,s,e,d₀.app⟩,ki.2.2⟩,
    (J₀.code.relation _ _).mpr ⟨k,j,kj.1,hj,c,⟨y,t,f,d₁.app⟩,kj.2.2⟩⟩

end Cell
end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
