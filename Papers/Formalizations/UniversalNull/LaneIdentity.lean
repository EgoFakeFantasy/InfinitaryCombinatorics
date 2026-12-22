import Formalizations.UniversalNull.LaneCombined
import Formalizations.UniversalNull.PointLift

/-! Idempotence of the lift of a pointwise identity forces it to be the
identity. This also removes every choice of representatives from the lift. -/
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


theoremₛ combined_order (one : move f h) :
    M.IsSetBijectionFromTo pairs h D D ∧
    ∀ x y u v, ent x u h → ent y v h → (ent x y V ↔ ent u v V) := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,act⟩ := one
  exact ⟨act.1,act.2.1⟩

include sys in
theoremₛ right_unit (one : move f h₁) (unit : move g h₂)
    (id : ∀ k x l y, Point_d M g k x l y → k = l ∧ x = y) :
    ∀ k x l y, Point_d M f k x l y ↔ ∃ i v, Point_d M f k x i v ∧ Point_d M g i v l y := by
  obtain_dep ⟨_,_,_,_,_,_,pf,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,pg,_⟩ := unit
  exact point_right_unit Z sys.1 pf pg id

include enum onto hw py sys grid fin ord top names pool step reg

theoremₛ combined_id (one : move f h)
    (id : ∀ k x l y, Point_d M f k x l y → k = l ∧ x = y) (hx : M.mem x D) : ent x x h := by
  have keep := one
  obtain_dep ⟨_,_,_,_,_,_,fp,_⟩ := keep
  exact lift_identity Z sys.1 (move := move) (fun h => combined_order Z h)
    (fun {_ _ _ _ _ _} i j k p {_ _ _} uv vy => combined_comp Z enum onto hw py sys grid fin ord top names pool step reg i j k p uv vy) fp one id hx

include big fixed in
theoremₛ combined_unique (one : move f h₁) (two : move f h₂) : h₁ = h₂ := by
  have keep := one
  obtain_dep ⟨_,_,_,_,_,_,fp,_⟩ := keep
  exact lift_unique Z hw sys.1 (move := move) (fun h => combined_order Z h)
    (fun {_ _ _ _ _ _} i j k p {_ _ _} uv vy => combined_comp Z enum onto hw py sys grid fin ord top names pool step reg i j k p uv vy)
    (fun hn p => combined_exists Z enum onto hw py sys grid fin ord top names pool step big reg fixed hn p)
    fp one two

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
