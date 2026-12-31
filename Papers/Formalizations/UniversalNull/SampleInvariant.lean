import Formalizations.UniversalNull.MoveTags
import Formalizations.UniversalNull.JointMotion
import Formalizations.UniversalNull.LabelValues

/-! Every element of the complete sample image is fixed by the unary
diagonal group, including infinite joins represented in the ground. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {U₀ V₀ D₀ K₀ G₀ : M.Domain}
  (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)
variable {K₁ L₁ F₁ q₁ t₁ f₀ Z₁ : M.Domain}
    (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (ck : Check_d M b w k)
    (table : LabelTable_d pairs w P K L B R b A k C I)
    (img : SampleImage_d zf K L a C S c K₁ L₁ D V z I F₁ q₁ t₁ f₀ Z₁)
    (tapes : UnaryBook_d pairs w P F π) (action : Action_d pairs D V G U)

include enum onto ord top names pool step big reg group hc high img action in
theoremₛ invariant_table (dom : ∀ p x, ent p x I → M.mem p K)
    (move : ∀ f g l d H, Reorders_d M w P B R f g → ent b b g → ent f l π →
      Check_d M b l d → NamedSpatial_d M B R A T d H →
      ∀ x y, Match_d M B R C g H x y → ∀ p, ent p x I ↔ ent p y I) :
    M.MemberSubset Z₁ U := by
  obtain_dep ⟨_,_,_,_,_,name,gn,hom,graph,_,ran,_⟩ := img
  intro Y hy
  obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
  have yd := hom.function.output_mem_of_pairMember ey
  refine (action.2.2.2.2 Y).mpr ⟨yd,?_⟩
  intro h hh
  obtain_dep ⟨f,fh⟩ := (group.2.1 h).mp hh
  obtain_dep ⟨_,_,_,g,l,d,H,_,reord,fix,fl,cf,named,diag⟩ := (group.2.2 f h).mp fh
  have motion := spatial_motion Z enum onto ord names named
  refine agreement_on_hits Z enum onto big hc high reg yd
    dom name gn.1 ((graph E Y).mp ey).2 diag
    (fun _ hx => match_forward Z enum onto ord top names pool step reord.1 motion hx)
    (fun _ hy => match_backward Z enum onto ord top names pool step reord.1 motion hy)
    (move f g l d H reord fix fl cf named)

include enum onto hw py ord top names pool step big reg group hc high ck table img tapes action in
theoremₛ sample_invariant : M.MemberSubset Z₁ U := by
  refine invariant_table Z enum onto ord top names pool step big reg group hc high img action
    (fun p x h => ((table p x).mp h).1) ?_
  intro f g l d H reord fix fl cf named
  have op := tapes.2 f l fl
  obtain_dep ⟨_,r,adm⟩ := tapes.1.2.1 f l fl
  intro x y xy p
  rw [table p x,table p y]
  exact and_congr Iff.rfl (and_congr (iff_of_true xy.1 xy.2.1)
    (move_label_rect Z enum onto hw py ord top names step reord fix op adm.1 cf named ck xy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
