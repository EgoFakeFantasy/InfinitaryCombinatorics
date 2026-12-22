import Formalizations.UniversalNull.FiberRegular
import Formalizations.UniversalNull.ForceMajority

/-! Binary joins of the positive sections accepted by a regular event
in one fixed forest extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "leB" => Below_d M B R B
variable {A' T' P' s' t' u' v' : (Ext).Domain}
   (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
   (vp : Qval_d M B R B Ω t P')
   (gb : Ω b) (hy : M.mem Y D)
local_alias "hit" => InFiber M Z B R Ω Y
local_alias "ez" => preserves_zfc_l ord Z gen
variable (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
include ord step reg gen va gb hy

theoremₛ fiber_member (hs : hit s') : (Ext).mem s' A' := by
  obtain_dep ⟨x,p,s,hx,gp,xp,vs⟩ := hs
  exact (two_step_fiber_l ord zf gen step gb va s').mpr
    ⟨x,p,s,(((reg.1 Y).mp hy).1 x hx).1,gp,xp,vs⟩

include hw py names big vt vp inj all in
theoremₛ fiber_union (hs : hit s') (ht : hit t') :
    ∃ u', hit u' ∧ ∀ x, (Ext).mem x u' ↔ (Ext).mem x s' ∨ (Ext).mem x t' := by
  have rand := read_full_random Z ord gen ι hw py names inj all step.base gb va vt vp
  have nat := (checked_law Z ez ι inj all hw py).1
  obtain_dep ⟨u,hu,un,law⟩ := random_binary ez nat rand
    (fiber_member Z ord step reg gen va gb hy hs) (fiber_member Z ord step reg gen va gb hy ht)
  refine ⟨u,fiber_regular Z ord step big reg gen va vt gb hy hu ?_,un⟩
  intro v hv vu
  exact (law v hv vu).elim (fun a => ⟨s',hs,a⟩) (fun a => ⟨t',ht,a⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
