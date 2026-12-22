import Formalizations.UniversalNull.LabelAction

/-! Restrict a represented action to an invariant carrier. Equality of two restricted moves never forces equality of the original labels. -/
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

variable (M : Structure.{u}) in
set_predicate LabelRestriction_d / labelRestriction_m (Q Γ Δ) in M :=
  ⟪∀ f g h, entry_sat_l(f,g,Γ) → entry_sat_l(f,h,Δ) →
    ∀ x y, entry_sat_l(x,y,h) ↔ x ∈ Q ∧ entry_sat_l(x,y,g)⟫

variable (rep : LabelAction_d pairs F Y T G Γ) (sub : M.MemberSubset Q Y)
    (stable : ∀ g, M.mem g G → ∀ x y, ent x y g → (M.mem x Q ↔ M.mem y Q))

include rep sub stable in
theoremₛ cut_motion (fg : ent f g Γ) :
    ∃ h, Aut_d M Q T Q h ∧ ∀ x y, ent x y h ↔ M.mem x Q ∧ ent x y g := by
  have orig := label_aut Z rep fg
  have law := stable g (rep.1.output_mem_of_pairMember fg)
  obtainₛ h,ff,read := ⟪x ∈ Q ↦ y ∈ Q | entry_sat_l(x,y,g)⟫ using pairs
  case total => exact fun x hx => orig.total _ (sub _ hx)
  case unique => exact fun x _ y v => orig.functional x y v
  refine ⟨h,aut_of_bij_l Z.1 (KP.exists_pair kp) ⟨⟨ff,?_⟩,?_⟩ ?_ ?_,read⟩
  · exact fun x y t xt yt => orig.injective _ _ _ ((read _ _).mp xt).2 ((read _ _).mp yt).2
  · intro y hy
    obtain_dep ⟨x,xy⟩ := orig.onto _ (sub _ hy)
    have hx := (law _ _ xy).mpr hy
    exact ⟨x,hx,(read x y).mpr ⟨hx,xy⟩⟩
  · exact fun _ _ _ _ xt ys => orig.order _ _ _ _ ((read _ _).mp xt).2 ((read _ _).mp ys).2
  exact fun x y xy => iff_of_false (proper Z (ff.input_mem_of_pairMember xy))
    (proper Z (ff.output_mem_of_pairMember xy))

include rep sub stable in
theoremₛ restrict_label_action : ∃ K Δ, LabelAction_d pairs F Q T K Δ ∧ LabelRestriction_d M Q Γ Δ := by
  obtain_dep ⟨A,aut⟩ := all_actions Z Q T
  obtainₛ Δ,ff,read := ⟪f ∈ F ↦ h ∈ A | aut_sat_l(Q,T,Q,h) ∧ ∃ g, entry_sat_l(f,g,Γ) ∧
    ∀ x y, entry_sat_l(x,y,h) ↔ x ∈ Q ∧ entry_sat_l(x,y,g)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨g,_,fg⟩ := rep.1.2.2 _ hf
    obtain_dep ⟨h,ah,law⟩ := cut_motion Z rep sub stable fg
    exact ⟨h,ah,g,fg,law⟩
  case unique =>
    rintro f _ h l ⟨ah,g,fg,gh⟩ ⟨al,k,fk,kl⟩
    have eq := rep.1.1.2 _ _ _ fg fk
    subst k
    exact aut_same Z ah al fun _ _ => (gh _ _).trans (kl _ _).symm
  obtainₛ K,ran := ⟪ranₛ(Δ)⟫
  refine ⟨K,Δ,⟨⟨ff.1,ff.2.1,?_⟩,ran,?_,?_⟩,?_⟩
  · intro f hf
    obtain_dep ⟨h,_,fh⟩ := ff.2.2 f hf
    exact ⟨h,(ran _).mpr ⟨f,fh⟩,fh⟩
  · intro h hh
    obtain_dep ⟨f,fh⟩ := (ran _).mp hh
    exact ((read _ _).mp fh).2.1
  · intro f g h a b c fa gb hc comp x y u xy yu
    obtain_dep ⟨_,_,r,fr,ra⟩ := (read _ _).mp fa
    obtain_dep ⟨_,_,s,gs,sb⟩ := (read _ _).mp gb
    obtain_dep ⟨_,_,t,ht,tc⟩ := (read _ _).mp hc
    exact (tc x u).mpr ⟨((ra x y).mp xy).1,rep.2.2.2 _ _ _ _ _ _ fr gs ht comp _ _ _
      ((ra x y).mp xy).2 ((sb y u).mp yu).2⟩
  intro f g h fg fh
  obtain_dep ⟨_,_,k,fk,kh⟩ := (read _ _).mp fh
  exact rep.1.1.2 _ _ _ fk fg ▸ kh

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
