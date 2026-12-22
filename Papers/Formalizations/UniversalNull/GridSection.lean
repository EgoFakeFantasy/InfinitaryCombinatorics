import Formalizations.UniversalNull.AdjointSection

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)

variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (sec : Section_d pairs U T D V g L) (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
variable (grid : Grid_d M C S U T f g X R)
    (ph : Projection_d pairs X R U T h)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u)

variable (M : Structure.{u}) in
set_predicate LeftColumn_d / leftColumn_m (C f L I) in M :=
  ⟪∀ p x, entry_sat_l(p,x,I) ↔ p ∈ C ∧
    ∃ i a, entry_sat_l(p,i,f) ∧ entry_sat_l(i,a,L) ∧ kpair_sat_l(x,p,a)⟫

include pr grid sec in
theoremₛ grid_section :
    ∃ I, LeftColumn_d M C f L I ∧ fn I C X ∧
      ∀ F, (∀ x p, ent x p F ↔ M.mem x X ∧ ∃ u, KPair_d M x p u) →
        Section_d pairs X R C S F I := by
  obtainₛ I,fi,rule := ⟪p ∈ C ↦ x ∈ X | ∃ i a,
    entry_sat_l(p,i,f) ∧ entry_sat_l(i,a,L) ∧ kpair_sat_l(x,p,a)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨i,hi,pi⟩ := pr.1.2.2 _ hp
    obtain_dep ⟨a,_,ia⟩ := sec.1.2.2 _ hi
    obtain_dep ⟨x,xa⟩ := (pairs).total p a
    exact ⟨x,i,a,pi,ia,xa⟩
  case unique =>
    rintro p _ x y ⟨i,a,pi,ia,xa⟩ ⟨j,b,pj,jb,yb⟩
    obtain rfl := pr.1.1.2 _ _ _ pi pj
    obtain rfl := sec.1.1.2 _ _ _ ia jb
    exact (pairs).unique xa yb
  case bound =>
    rintro p x hp ⟨i,a,pi,ia,xa⟩
    exact (grid.1 _).mpr ⟨_,hp,_,sec.1.output_mem_of_pairMember ia,xa,i,pi,sec.2.1 _ _ ia⟩
  refine ⟨I,rule,fi,?_⟩
  intro F left
  refine ⟨fi,?_,?_⟩
  · intro p x px
    obtain_dep ⟨_,_,a,_,_,xa⟩ := (rule _ _).mp px
    exact (left _ _).mpr ⟨fi.output_mem_of_pairMember px,a,xa⟩
  intro y q p x yq px
  obtain_dep ⟨hy,a,ya⟩ := (left _ _).mp yq
  obtain_dep ⟨_,j,b,pj,jb,xb⟩ := (rule _ _).mp px
  obtain_dep ⟨r,_,t,_,key,i,ri,ti⟩ := (grid.1 _).mp hy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key ya
  refine (grid.2 _ _).trans ?_
  refine ⟨fun h => ((coord ya xb).mp h.2.2).1,?_⟩
  intro qp
  exact ⟨hy,fi.output_mem_of_pairMember px,(coord ya xb).mpr
    ⟨qp,(sec.2.2 _ _ _ _ ti jb).mpr (pr.2.2.1 _ _ _ _ ri pj qp)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
