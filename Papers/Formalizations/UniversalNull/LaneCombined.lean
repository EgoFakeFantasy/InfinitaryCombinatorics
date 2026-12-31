import Formalizations.UniversalNull.LaneForest
import Formalizations.UniversalNull.DiagonalLaw
import Formalizations.UniversalNull.LaneAction

/-! A single diagonal map exists for each prefix replacement. On the whole
completion the product agrees with the composite keyed replacement. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (grid : Bits_d M w I J o e) (fin : Finite_d pairs w I)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
local_alias "move" => Combined_d pairs w P X I J o e B R b A T C D V
variable (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
include enum onto hw py sys grid fin ord top names pool step reg

include big fixed in
theoremₛ combined_exists (hN : M.mem N w) (fp : Pieces_d pairs w P X N f) : ∃ h, move f h := by
  obtain_dep ⟨g,aut,read⟩ := forest_motion Z hw py hN sys fp
  obtain_dep ⟨_,F,r,_,_,op,_,adm⟩ := lane_action Z hw py sys.1 hN fp grid fin
  obtain_dep ⟨d,H,h,cf,_,named,_,act⟩ := spatialLift_in_model Z enum onto w P F r B R b A T t W C S
    D V z g hw py adm ord step.base top names pool step big reg aut
  have order : Reorders_d M w P B R f g := ⟨aut,read⟩
  exact ⟨h,N,hN,g,F,d,H,fp,order,fixed f g order,op,cf,named,act⟩

theoremₛ combined_comp (one : move f₁ h₁) (two : move f₂ h₂) (three : move f₃ h₃)
    (comp : ∀ k x l y, Point_d M f₃ k x l y ↔ ∃ i v, Point_d M f₁ k x i v ∧ Point_d M f₂ i v l y)
    (xy : ent x y h₁) (yu : ent y u h₂) : ent x u h₃ := by
  obtain_dep ⟨n,hn,g₁,F₁,d₁,H₁,p₁,a₁,fix,op₁,c₁,name₁,m₁⟩ := one
  obtain_dep ⟨m,hm,g₂,F₂,d₂,H₂,p₂,a₂,_,op₂,c₂,name₂,m₂⟩ := two
  obtain_dep ⟨l,hl,g₃,F₃,d₃,H₃,p₃,a₃,_,op₃,c₃,name₃,m₃⟩ := three
  have base := reorders_comp Z sys p₁ comp a₁ a₂ a₃
  have unif : RandomInput.Uniform_d M w F₂ := by balance [operation_uniform]
  have spatial_composition : ∀ x y u, ent x y F₁ → ent y u F₂ → ent x u F₃ := by
    intro i j k ij jk
    balance [operation_comp,sys.1]
  exact diagonal_product Z enum onto ord top names hw op₁.1 op₂.1 unif spatial_composition
    c₁ c₂ c₃ name₁ name₃ name₂ step a₁.1 a₂.1 fix base pool reg m₁ m₂ m₃ xy yu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
