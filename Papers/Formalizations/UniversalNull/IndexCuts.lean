import Formalizations.UniversalNull.PlacedArrival
import Formalizations.UniversalNull.CutHeights
import Formalizations.UniversalNull.MarkedAssembly

/-! Recover the support-bounded null cuts from the local algebra maps, without choosing a common presentation for different fibres. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (book : LayoutBook_d pairs a c u Λ I J O H)
    (tables : TableReading pairs a c I J O H Δ B D₀ K V N S R)
    (named : NamedPoints_d M D₀ N)
    (sys : Fibres M B R B D₀ S)
variable (cat : Catalogue pairs a k c B D₀ F L U)
    (lab : ∀ i d b X, ent i d K → KPair_d M i b X → ent d b L ∧ ent d X U)
    (ready : ∀ d, M.mem d D → ∀ θ E v h W, Template_d M d θ E v h W →
      Printable_d pairs w a k θ E v h)

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- The last square at a null mark. Here A₂ and A₄ are the left and right
algebras at the mark in the later diagram. A₃ is its whole top. -/
set_predicate NullFace_d / nullFace_m
    (w c u Λ i₂ i₃ A₁ T₁ z₁ f₁ r₁ h₁ E W) in M using I₀ :=
  ⟪∃ A₂ T₂ z₂ f₂ r₂ h₂ A₃ T₃ z₃ f₃ r₃ h₃ A₄ T₄ z₄ h g j Θ Ψ E₀ X₀,
    realizesTop_sat_l(c,u,Λ,i₂,A₂,T₂,z₂,f₂,r₂,h₂) ∧ realizesTop_sat_l(c,u,Λ,i₃,A₃,T₃,z₃,f₃,r₃,h₃) ∧
    BooleanZF.cba_sat_l(A₄,T₄,z₄) ∧ BooleanZF.cbh_sat_l(A₁,T₁,z₁,A₄,T₄,z₄,h) ∧
    (∀ x y p, entry_sat_l(x,p,h) → entry_sat_l(y,p,h) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    BooleanZF.cbh_sat_l(A₄,T₄,z₄,A₃,T₃,z₃,g) ∧
    (∀ x y p, entry_sat_l(x,p,g) → entry_sat_l(y,p,g) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    composite_sat_l(h,g,Θ) ∧ Formula.satisfies_isFunctionFromTo_iff(Θ,A₁,A₃) ∧
    keepsTags_sat_l(r₁,h₁,f₁,r₃,h₃,f₃,Θ) ∧ BooleanZF.cbh_sat_l(A₂,T₂,z₂,A₄,T₄,z₄,j) ∧
    (∀ x y p, entry_sat_l(x,p,j) → entry_sat_l(y,p,j) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    composite_sat_l(j,g,Ψ) ∧ Formula.satisfies_isFunctionFromTo_iff(Ψ,A₂,A₃) ∧
    keepsTags_sat_l(r₂,h₂,f₂,r₃,h₃,f₃,Ψ) ∧
    (∀ x, x ∈ E₀ ↔ x ∈ A₄ ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z₄)) ∧
    (∀ y, y ∈ X₀ ↔ ∃ x ∈ A₂, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z₂) ∧ entry_sat_l(x,y,j)) ∧
    keepsFast_sat_l(w,E,T₁,W,E₀,T₄,X₀,h)⟫

set_predicate IndexCuts_d / indexCuts_m (w T c u Λ I Δ) in M using I₀ :=
  ⟪∀ i₀ ∈ I, ∀ α ∈ c, ∃ i₁ ∈ I, entry_sat_l(i₁,i₀,Δ) ∧
    ∃ A₀ T₀ z₀ f₀ r₀ h₀ A₁ T₁ z₁ f₁ r₁ h₁ X G F E W,
      realizesTop_sat_l(c,u,Λ,i₀,A₀,T₀,z₀,f₀,r₀,h₀) ∧ realizesTop_sat_l(c,u,Λ,i₁,A₁,T₁,z₁,f₁,r₁,h₁) ∧
      cohenVertex_sat_l(w,T,A₀,T₀,z₀,A₁,T₁,z₁,X,G,F,E,W) ∧ keepsTags_sat_l(r₀,h₀,f₀,r₁,h₁,f₁,F) ∧
      ∀ i₃ ∈ I, entry_sat_l(i₃,i₁,Δ) → ∃ i₂ ∈ I, entry_sat_l(i₃,i₂,Δ) ∧ entry_sat_l(i₂,i₀,Δ) ∧
        (∀ l ∈ I, entry_sat_l(i₃,l,Δ) → ∀ b Y, kpair_sat_l(l,b,Y) → Y ⊆ α → entry_sat_l(i₂,l,Δ)) ∧
        NullFace_d(w,c,u,Λ,i₂,i₃,A₁,T₁,z₁,f₁,r₁,h₁,E,W)⟫
end

include col book tables named sys cat lab ready in
theoremₛ cuts_from_indices (cuts : IndexCuts_d pairs w T c u Λ I Δ) :
    SupportCuts_d pairs w T c D₀ R S U := by
  intro t ht α ac
  obtain_dep ⟨i₀,hi,it⟩ := tables.bij.2 t ht
  obtain_dep ⟨i₁,hj,ji,A₀,T₀,z₀,f₀,r₀,h₀,A₁,T₁,z₁,f₁,r₁,h₁,X,G,F',E,W,src,dst,vertex,keep,later⟩ :=
    cuts i₀ hi α ac
  obtain_dep ⟨e,he,je⟩ := tables.bij.1.1.2.2 _ hj
  obtain_dep ⟨P₀,left⟩ := fibre_top Z col book tables named sys ready it src
  obtain_dep ⟨P₁,born⟩ := fibre_top Z col book tables named sys ready je dst
  refine ⟨e,he,(tables.steps _ _ _ _ je it).mpr ji,E,T₁,W,P₁,
    placed_birth Z tables named vertex left born it je ji keep,?_⟩
  intro s hs se
  obtain_dep ⟨i₃,hl,us⟩ := tables.bij.2 s hs
  have uj := (tables.steps _ _ _ _ us je).mp se
  obtain_dep ⟨i₂,hm,ul,li,low,face⟩ := later i₃ hl uj
  obtain_dep ⟨d,hd,ld⟩ := tables.bij.1.1.2.2 _ hm
  refine ⟨d,hd,(tables.steps _ _ _ _ us ld).mpr ul,(tables.steps _ _ _ _ ld it).mpr li,?_,?_⟩
  · intro v hv sv Y vy small
    obtain_dep ⟨j,iv,jn⟩ := tables.bij.2 v hv
    obtain_dep ⟨_,X,_,_,_,_,_,_,⟨b,jb,_⟩,_⟩ := (book.1 _).mp iv
    obtain_dep ⟨_,_,fu⟩ := cat.supports
    obtain rfl := fu.1.2 _ _ _ (lab _ _ _ _ jn jb).2 vy
    exact (tables.steps _ _ _ _ ld jn).mpr
      (low _ iv ((tables.steps _ _ _ _ us jn).mp sv) b X jb small)
  obtain_dep ⟨A₂,T₂,z₂,f₂,r₂,h₂,A₃,T₃,z₃,f₃,r₃,h₃,A₄,T₄,z₄,h,g,j,Θ,Ψ,E₀,X₀,
    a,b,mid,cut,mono,inc,inj,comp,ft,keep',inBase,one,along,fp,labels,pos,part,move⟩ := face
  obtain_dep ⟨P₂,below⟩ := fibre_top Z col book tables named sys ready ld a
  obtain_dep ⟨P₃,right⟩ := fibre_top Z col book tables named sys ready us b
  exact fun _ _ => placed_arrival Z tables named vertex born below right je ld us uj ul mid
    b.1 cut mono inc inj comp ft keep' inBase one along fp labels pos part move

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
