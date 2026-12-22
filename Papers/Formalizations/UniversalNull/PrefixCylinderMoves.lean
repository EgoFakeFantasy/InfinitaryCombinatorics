import Formalizations.UniversalNull.PrefixCover

/-! Transport the given moves to the embedded forest algebra. These are
graphs on the cylinder subalgebra, the exact domain needed to move q.
No action on arbitrary random sections is used in this construction. -/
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
variable {A₁ S₁ A₂ S₂ z₂ H₁ H₂ D₂ V₂ q₁ W₁ W₂ W₃ G₁ R₁ ψ : M.Domain}

variable (M : Structure.{u}) in
set_predicate OnCylinders_d / onCylinders_m (H h g) in M :=
  ⟪(∀ t ∈ g, ∃ u v, kpair_sat_l(t,u,v)) ∧
    ∀ u v, entry_sat_l(u,v,g) ↔ ∃ x y, entry_sat_l(x,y,h) ∧ entry_sat_l(x,u,H) ∧ entry_sat_l(y,v,H)⟫

theoremₛ cylinder_moves (fr : M.IsSetFunctionFromTo pairs r F G)
    (left : BooleanZF.Cbh_d pairs A S z A₁ S₁ z H₁) :
    ∃ G₁ ψ, M.IsSetFunctionFromTo pairs ψ F G₁ ∧ card G₁ F ∧ ExtendsAction_d M F r H₁ G₁ ψ ∧
      ∀ f h g, ent f h r → ent f g ψ → OnCylinders_d M H₁ h g := by
  obtainₛ Q,qq := ⟪A₁ × A₁⟫ using pairs
  obtainₛ B,pq := ⟪𝒫(Q)⟫
  have out {x u} (e : ent x u H₁) := left.function.output_mem_of_pairMember e
  obtainₛ ψ,fn,graph := ⟪f ∈ F ↦ g ∈ B | ∃ h, entry_sat_l(f,h,r) ∧ onCylinders_sat_l(H₁,h,g)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨h,_,fh⟩ := fr.2.2 f hf
    obtainₛ g,rel,rule := ⟪u,v ∈ A₁ | ∃ x y, entry_sat_l(x,y,h) ∧ entry_sat_l(x,u,H₁) ∧
      entry_sat_l(y,v,H₁)⟫ using pairs
    refine ⟨g,h,fh,rel.1,?_⟩
    intro u v
    refine (rule u v).trans ⟨fun a => a.2.2,?_⟩
    rintro ⟨x,y,xy,xu,yv⟩
    exact ⟨out xu,out yv,x,y,xy,xu,yv⟩
  case unique =>
    rintro f _ g k ⟨h,fh,first⟩ ⟨l,fl,second⟩
    have eq := fr.1.2 f h l fh fl
    subst l
    apply Z.1.eq_of_same_members g k
    intro t
    constructor
    · intro ht
      obtain_dep ⟨u,v,tuv⟩ := first.1 t ht
      obtain_dep ⟨s,suv,hs⟩ := (second.2 u v).mpr ((first.2 u v).mp ⟨t,tuv,ht⟩)
      exact (pairs).unique suv tuv ▸ hs
    intro ht
    obtain_dep ⟨u,v,tuv⟩ := second.1 t ht
    obtain_dep ⟨s,suv,hs⟩ := (first.2 u v).mpr ((second.2 u v).mp ⟨t,tuv,ht⟩)
    exact (pairs).unique suv tuv ▸ hs
  case bound =>
    rintro f g _ ⟨h,_,spec⟩
    apply (pq g).mpr
    intro t ht
    obtain_dep ⟨u,v,tuv⟩ := spec.1 t ht
    obtain_dep ⟨x,y,_,xu,yv⟩ := (spec.2 u v).mp ⟨t,tuv,ht⟩
    exact (qq t).mpr ⟨u,out xu,v,out yv,tuv⟩
  obtainₛ G₁,ran := ⟪ranₛ(ψ)⟫
  have rule f h g (fh : ent f h r) (fg : ent f g ψ) : OnCylinders_d M H₁ h g := by
    obtain_dep ⟨_,l,fl,spec⟩ := (graph f g).mp fg
    exact (fr.1.2 f l h fl fh) ▸ spec
  have mv : M.IsSetFunctionFromTo pairs ψ F G₁ := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro f hf
    obtain_dep ⟨g,_,fg⟩ := fn.2.2 f hf
    exact ⟨g,(ran g).mpr ⟨f,fg⟩,fg⟩
  refine ⟨G₁,ψ,mv,family_size Z fn ran,?_,rule⟩
  intro f hf h fh
  obtain_dep ⟨g,hg,fg⟩ := mv.2.2 f hf
  exact ⟨g,hg,fg,fun x y u v xy xu yv => ((rule f h g fh fg).2 u v).mpr ⟨x,y,xy,xu,yv⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
