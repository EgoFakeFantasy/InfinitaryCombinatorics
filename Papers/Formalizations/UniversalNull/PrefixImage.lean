import Formalizations.UniversalNull.PrefixCompose
import Formalizations.UniversalNull.PrefixAction

/-! The action map itself belongs to the model. Its range consists
exactly of the regular-open lifts and is internally countable. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Family_d / family_m (w P X F) in M using K₀ :=
  ⟪∀ f, f ∈ F ↔ ∃ n ∈ w, pieces_sat_l(w,P,X,n,f)⟫

set_predicate Induces_d / induces_m (w P D V A S f h) in M using K₀ :=
  ⟪∃ g, aut_sat_l(D,V,D,g) ∧ (∀ p q, entry_sat_l(p,q,g) ↔
    p ∈ D ∧ q ∈ D ∧ reindexed_sat_l(w,P,f,p,q)) ∧ lift_sat_l(D,A,S,g,h)⟫

set_predicate Acts_d / acts_m (w P D V A S F G r) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(r,F,G) ∧
    (∀ h, h ∈ G ↔ ∃ f, entry_sat_l(f,h,r)) ∧
    ∀ f h, entry_sat_l(f,h,r) ↔ f ∈ F ∧ Induces_d(w,P,D,V,A,S,f,h)⟫
end

theoremₛ family_exists (w P X : M.Domain) : ∃ F, Family_d pairs w P X F := by
  obtainₛ Y,space := ⟪X ⟶ X⟫ using pairs
  obtainₛ F,cut := ⟪f ∈ Y | ∃ n ∈ w, pieces_sat_l(w,P,X,n,f)⟫ using pairs
  refine ⟨F,fun f => (cut f).trans ⟨And.right,?_⟩⟩
  rintro ⟨n,hn,fp⟩
  exact ⟨(space f).mpr fp.1.1.1,n,hn,fp⟩

theoremₛ induced_unique (a : Induces_d pairs w P D V A S f h)
    (b : Induces_d pairs w P D V A S f t) : h = t := by
  obtain_dep ⟨i,ai,gi,li⟩ := a
  obtain_dep ⟨j,aj,gj,lj⟩ := b
  have eq := (show M.IsSetRelation pairs i from ai.graph).eq_of_pairMember_iff Z.1 aj.graph
    (fun p q => (gi p q).trans (gj p q).symm)
  subst j
  exact li.1.1.1.1.1.eq_of_pairMember_iff Z.1 lj.1.1.1.1.1
    (fun x y => (li.2.1 x y).trans (lj.2.1 x y).symm)

theoremₛ acts_exists (hw : M.IsOmega w) (power : pow P w)
    (sys : System_d pairs w P X T R b D V) (ord : Cond_order_d M D V D)
    (reg : Regular_d M D V A S z) (fam : Family_d pairs w P X F) :
    ∃ G r, Acts_d pairs w P D V A S F G r ∧ card G F := by
  obtainₛ Y,space := ⟪A ⟶ A⟫ using pairs
  obtainₛ r,fn,read := ⟪f ∈ F ↦ h ∈ Y | induces_sat_l(w,P,D,V,A,S,f,h)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    obtain_dep ⟨g,aut,graph⟩ := forest_motion Z hw power hn sys fp
    obtain_dep ⟨h,lift⟩ := lift_motion Z ord reg aut
    exact ⟨h,g,aut,graph,lift⟩
  case unique => exact fun _ _ _ _ => induced_unique Z
  case bound => exact fun _ h _ ⟨_,_,_,lift⟩ => (space h).mpr lift.1.1.1
  obtainₛ G,ran := ⟪ranₛ(r)⟫
  refine ⟨G,r,⟨⟨fn.1,fn.2.1,?_⟩,ran,read⟩,family_size Z fn ran⟩
  intro f hf
  obtain_dep ⟨h,_,fh⟩ := fn.2.2 f hf
  exact ⟨h,(ran h).mpr ⟨f,fh⟩,fh⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
