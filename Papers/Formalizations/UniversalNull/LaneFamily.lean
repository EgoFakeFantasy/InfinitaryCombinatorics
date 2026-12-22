import Formalizations.UniversalNull.LaneIdentity

/-! Collect the whole action using the functional graph constructor.
Its range has size at most that of the original group of replacements. -/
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
variable {ψ : M.Domain} (fam : Family_d pairs w P X F)
variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate FullAction_d / fullAction_m (w P X I J o e B R b A T C D V F G ψ) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(ψ,F,G) ∧
    (∀ h, h ∈ G ↔ ∃ f, entry_sat_l(f,h,ψ)) ∧
    ∀ f h, entry_sat_l(f,h,ψ) ↔ f ∈ F ∧ combined_sat_l(w,P,X,I,J,o,e,B,R,b,A,T,C,D,V,f,h)⟫

include enum onto hw py sys grid fin ord top names pool step reg fam

include big fixed in
theoremₛ full_action :
    ∃ G ψ, FullAction_d pairs w P X I J o e B R b A T C D V F G ψ ∧ card G F := by
  obtainₛ Q,space := ⟪D ⟶ D⟫ using pairs
  obtainₛ ψ,fn,read := ⟪f ∈ F ↦ h ∈ Q | combined_sat_l(w,P,X,I,J,o,e,B,R,b,A,T,C,D,V,f,h)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    balance [combined_exists]
  case unique =>
    intro f _ h₁ h₂ one two
    balance [combined_unique]
  case bound => exact fun _ h _ one => (space h).mpr (combined_order Z one).1.1.1
  obtainₛ G,ran := ⟪ranₛ(ψ)⟫
  refine ⟨G,ψ,⟨⟨fn.1,fn.2.1,?_⟩,ran,read⟩,family_size Z fn ran⟩
  intro f hf
  obtain_dep ⟨h,_,fh⟩ := fn.2.2 f hf
  exact ⟨h,(ran h).mpr ⟨f,fh⟩,fh⟩

theoremₛ full_group (group : FullAction_d pairs w P X I J o e B R b A T C D V F G ψ) :
    ∃ U, Action_d pairs D V G U := by
  exact lift_group Z hw py sys.1 (move := move) (fun h => combined_order Z h)
    (fun {_ _ _ _ _ _} i j k p {_ _ _} uv vy => combined_comp Z enum onto hw py sys grid fin ord top names pool step reg i j k p uv vy) fam group

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
