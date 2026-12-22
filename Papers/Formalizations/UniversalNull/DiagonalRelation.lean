import Formalizations.UniversalNull.DiagonalMoved

/-! The normalized names need not be canonical. Composition follows from
the forced graph description even after moving the inner name. -/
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

theoremₛ forced_comp (hb : M.mem b B) (other : FactorNames_d M B R A' T' t')
    (two : NamedSpatial_d M B R A' T' u₂ H₂)
    (hp : M.mem p B) (nx : Name_d M B x) (ny : Name_d M B y) (nz : Name_d M B z)
    (xy : Rel_force_d M B R B H₂ p x y) (yz : Rel_force_d M B R B H₁ p y z) :
    Rel_force_d M B R B H₃ p x z := by
  apply forced_relation Z enum onto ord hp three.2.1 nx nz
  intro Ω gen gp x' z' h₃ vx vz vh₃
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf gen (gen.upward p b gp hb (top p hp))
  obtain_dep ⟨_,va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨_,vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨_,vy⟩ := name_value_l (R := R) (z := B) (U := Ω) ny
  obtain_dep ⟨_,vh₁⟩ := name_value_l (R := R) (z := B) (U := Ω) one.2.1
  obtain_dep ⟨_,vh₂⟩ := name_value_l (R := R) (z := B) (U := Ω) two.2.1
  have act₁ := spatial_value Z ord one gen va vt (chk f₁ u₁ c₁) vh₁
  have act₂ := spatial_same Z ord names other two gen va vt (chk f₂ u₂ c₂) vh₂
  have act₃ := spatial_value Z ord three gen va vt (chk f₃ u₃ c₃) vh₃
  obtain_dep ⟨w',hw',random,_⟩ := read_random Z ord names gen hp gp va vt vp
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have eq := ez.1.eq_of_same_members w' (ι w) (fun i => ⟨hw'.2 _ nat.1 i,nat.2 _ hw'.1 i⟩)
  subst w'
  refine realized_comp ez nat random.2.1.1 ?_ (image_function_l ι inj full fn)
    (image_function_l ι inj full gn) (check_uniform Z ez ι inj full unif)
    act₁ act₂ act₃ ((rel_force_truth_l ord zf gen vx vy vh₂).mp ⟨p,gp,xy⟩)
      ((rel_force_truth_l ord zf gen vy vz vh₁).mp ⟨p,gp,yz⟩)
  intro a b c ab bc
  obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_entry_pull_l kp ez.1 ι inj full ab
  obtain_dep ⟨l,m,lm,el,rfl⟩ := image_entry_pull_l kp ez.1 ι inj full bc
  have e := inj el
  subst l
  exact (image_entry_iff_l ι inj full (KP.exists_pair kp) ez.1 i m f₃).mp (comp i j m ij lm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
