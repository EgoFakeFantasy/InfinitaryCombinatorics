import Formalizations.UniversalNull.GroupImage
import Formalizations.UniversalNull.PointLift

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

include Z in
theoremₛ point_entry (rx : KPair_d M r k x) (sy : KPair_d M s l y) :
    Point_d M f k x l y ↔ ent r s f := by
  refine ⟨?_,fun e => ⟨r,s,rx,sy,e⟩⟩
  rintro ⟨u,v,ux,vy,uv⟩
  exact (pairs).unique ux rx ▸ (pairs).unique vy sy ▸ uv

include cart in
theoremₛ point_composite (ff : fn f X X) (comp : Composite_d M f g h) :
    ∀ k x l y, Point_d M h k x l y ↔ ∃ i a, Point_d M f k x i a ∧ Point_d M g i a l y := by
  intro k x l y
  obtain_dep ⟨r,rx⟩ := (pairs).total k x
  obtain_dep ⟨s,sy⟩ := (pairs).total l y
  rw [point_entry Z rx sy,comp r s]
  constructor
  · rintro ⟨v,rv,vs⟩
    obtain_dep ⟨i,_,a,_,va⟩ := (cart v).mp (ff.output_mem_of_pairMember rv)
    exact ⟨i,a,(point_entry Z rx va).mpr rv,(point_entry Z va sy).mpr vs⟩
  rintro ⟨i,a,xa,ay⟩
  obtain_dep ⟨v,va⟩ := (pairs).total i a
  exact ⟨v,(point_entry Z rx va).mp xa,(point_entry Z va sy).mp ay⟩

include cart in
theoremₛ composite_of_points (ff : fn f X X) (fg : fn g X X) (fh : fn h X X)
    (comp : ∀ k x l y, Point_d M h k x l y ↔ ∃ i a, Point_d M f k x i a ∧ Point_d M g i a l y) :
    Composite_d M f g h := by
  intro r s
  constructor
  · intro rs
    obtain_dep ⟨k,_,x,_,rx⟩ := (cart r).mp (fh.input_mem_of_pairMember rs)
    obtain_dep ⟨l,_,y,_,sy⟩ := (cart s).mp (fh.output_mem_of_pairMember rs)
    obtain_dep ⟨i,a,xa,ay⟩ := (comp _ _ _ _).mp ((point_entry Z rx sy).mpr rs)
    obtain_dep ⟨v,va⟩ := (pairs).total i a
    exact ⟨v,(point_entry Z rx va).mp xa,(point_entry Z va sy).mp ay⟩
  rintro ⟨v,rv,vs⟩
  obtain_dep ⟨k,_,x,_,rx⟩ := (cart r).mp (ff.input_mem_of_pairMember rv)
  obtain_dep ⟨l,_,y,_,sy⟩ := (cart s).mp (fg.output_mem_of_pairMember vs)
  obtain_dep ⟨i,_,a,_,va⟩ := (cart v).mp (ff.output_mem_of_pairMember rv)
  exact (point_entry Z rx sy).mp ((comp _ _ _ _).mpr
    ⟨i,a,(point_entry Z rx va).mpr rv,(point_entry Z va sy).mpr vs⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
