import Formalizations.UniversalNull.DiagonalRelation
import YesMetaZFC.Tactic.Core

/-! Composition in the matching relation. A representative moved twice
is a valid representative for the composite, with no strengthening. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}
variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs f₁ P P)
    (gn : M.IsSetFunctionFromTo pairs f₂ P P) (unif : Uniform_d M w f₂)
    (comp : ∀ a b c, ent a b f₁ → ent b c f₂ → ent a c f₃)
    (c₁ : Check_d M b f₁ u₁) (c₂ : Check_d M b f₂ u₂) (c₃ : Check_d M b f₃ u₃)
    (one : NamedSpatial_d M B R A T u₁ H₁) (three : NamedSpatial_d M B R A T u₃ H₃)
include enum onto ord top names hw fn gn unif comp c₁ c₂ c₃ one three
variable (two : NamedSpatial_d M B R A T u₂ H₂)
    (step : Two_step_d M B R B b A T W C S)
    (a₁ : Aut_d M B R B g₁) (a₂ : Aut_d M B R B g₂) (fixed : ent b b g₁)
    (base : ∀ p r, ent p r g₃ ↔ ∃ q, ent p q g₂ ∧ ent q r g₁)
include two step a₁ a₂ fixed base

theoremₛ match_product (xy : Match_d M B R C g₂ H₂ x y) (yz : Match_d M B R C g₁ H₁ y z) :
    Match_d M B R C g₃ H₃ x z := by
  obtain_dep ⟨hx,hy,p,s,q,u,v,xp,yq,pq,sv,vu⟩ := xy
  obtain_dep ⟨_,hz,q',u',r,l,j,yq',zr,qr,uj,jl⟩ := yz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yq yq'
  obtain_dep ⟨i,vi⟩ := nmap_exists_l M zf g₁ v
  refine ⟨hx,hz,p,s,r,l,i,xp,zr,(base p r).mpr ⟨q,pq,qr⟩,nmap_comp_l zf base sv vi,?_⟩
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yq).mp hy).1,step.closed⟩
  have nl : Name_d M B l := ⟨W,((two_step_mem_l step zr).mp hz).1,step.closed⟩
  have valid x y (e : ent x y g₁) := (a₁.domain x y e).2
  have nv := nmap_name_l M zf (fun x y h => (a₂.domain x y h).2) sv
  have ni := nmap_name_l M zf valid vi
  have nj := nmap_name_l M zf valid uj
  obtain_dep ⟨A',ma⟩ := nmap_exists_l M zf g₁ A
  obtain_dep ⟨T',mt⟩ := nmap_exists_l M zf g₁ T
  obtain_dep ⟨t',mh⟩ := nmap_exists_l M zf g₁ t
  obtain_dep ⟨H',mk⟩ := nmap_exists_l M zf g₁ H₂
  have other : FactorNames_d M B R A' T' t' := by balance [moved_names]
  have moved : NamedSpatial_d M B R A' T' u₂ H' := by balance [moved_spatial]
  have ij : Rel_force_d M B R B H' r i j := by balance [moved_relation,two.2.1]
  have hr := valid q r qr
  exact forced_comp Z enum onto ord top names hw fn gn unif comp c₁ c₂ c₃ one three
    step.base other moved hr ni nj nl ij jl

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
