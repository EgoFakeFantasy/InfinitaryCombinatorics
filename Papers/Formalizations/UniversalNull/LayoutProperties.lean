import Formalizations.UniversalNull.LayoutArrows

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

variable (ready : ∀ d, M.mem d D → ∀ θ E v h W, Template_d M d θ E v h W →
      Printable_d pairs w a k θ E v h)
    (bk : LayoutBook_d pairs a c u Λ I J O H)

include col ready in
theoremₛ printed (p : Placed_d pairs c u Λ i d X θ r E v h W) :
    Printable_d pairs w a k θ E v h := by
  obtain_dep ⟨_,_,db⟩ := p.1
  exact ready _ (col.1.input_mem_of_pairMember db) _ _ _ _ _ p.2.2.2.1

include col ready bk sk hw in
theoremₛ layout_properties :
    (∀ i x g, ent i g H → M.mem x a → ent i x J → ∃ α, M.mem α c ∧ ent x α g) ∧
    (∀ i x y g α, ent i g H → M.mem x a → M.mem y a → ent i x J → ent i y J →
      ent x α g → ent y α g → x = y) ∧
    (∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J) ∧
    (∀ i, M.mem i I → ∃ b X, KPair_d M i b X ∧ M.mem b k ∧ M.MemberSubset X c ∧ card X a) ∧
     ∀ i, M.mem i I → StagePrice_d pairs w a J O H i := by
  obtain_dep ⟨_,fh⟩ := bk.2.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x g ig xa ix
    obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (bk.1 _).mp (fh.input_mem_of_pairMember ig)
    obtain ⟨_,pts,names⟩ := bk.2.2.2 _ _ _ _ _ _ _ _ _ p
    obtain_dep ⟨n,hn,xn⟩ := (printed Z col ready p).2.2.2.1 _ (((pts _).mp ix).2)
    obtain_dep ⟨α,hα,an⟩ := p.2.2.2.2.2.1.2 _ hn
    exact ⟨α,p.2.1 _ hα,((names _ ig).2 _ _).mpr ⟨xa,n,xn,an⟩⟩
  · intro i x y g α ig _ _ ix iy xa ya
    obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (bk.1 _).mp (fh.input_mem_of_pairMember ig)
    obtain ⟨_,pts,names⟩ := bk.2.2.2 _ _ _ _ _ _ _ _ _ p
    obtain_dep ⟨_,n,xn,an⟩ := ((names _ ig).2 _ _).mp xa
    obtain_dep ⟨_,m,ym,am⟩ := ((names _ ig).2 _ _).mp ya
    have ff := p.2.2.2.2.2.1.1.1
    obtain rfl := ff.1.2 _ _ _ an am
    exact (printed Z col ready p).2.2.2.2.1 _ (((pts _).mp ix).2) _ (((pts _).mp iy).2) _
      (ff.output_mem_of_pairMember an) xn ym
  · intro i hi
    obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (bk.1 _).mp hi
    obtain_dep ⟨x,hx,xa⟩ := (printed Z col ready p).2.2.1
    exact ⟨x,xa,((bk.2.2.2 _ _ _ _ _ _ _ _ _ p).2.1 x).mpr ⟨xa,hx⟩⟩
  · intro i hi
    obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (bk.1 _).mp hi
    obtain_dep ⟨b,bx,db⟩ := p.1
    exact ⟨b,X,bx,col.1.output_mem_of_pairMember db,p.2.1,
      rank_size Z sk (printed Z col ready p).1 p.2.2.2.2⟩
  intro i hi
  obtain_dep ⟨d,X,θ,r,E,v,h,W,p⟩ := (bk.1 _).mp hi
  exact placed_price Z hw bk p (printed Z col ready p)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
