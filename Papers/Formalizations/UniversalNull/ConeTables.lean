import Formalizations.UniversalNull.DiagramRun
import Formalizations.UniversalNull.RunUnion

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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
open Insertion
variable {i₀ i₁ i₂ Γ Θ Φ Ψ Ω Λ : M.Domain}

include reg in
theoremₛ cone_tables (I D E C : M.Domain) :
    ∃ X R L, fn R X I ∧
      (∀ x, M.mem x X ↔ ∃ e, M.mem e I ∧ ∃ F, Tr_node_d pairs k D F ∧ KPair_d M x e F) ∧
      (∀ x e, ent x e R ↔ M.mem x X ∧ ∃ F, KPair_d M x e F) ∧
      ∀ s θ, M.mem θ k → fn s θ X → ∀ x, ent s x L ↔ DiagramCone_d pairs I D E C θ s x := by
  obtain_dep ⟨A,tree⟩ := tr_space_l pairs zf reg.1.1 D
  obtainₛ X,pr := ⟪I × A⟫ using pairs
  obtainₛ R,fr,read := ⟪x ∈ X ↦ e ∈ I | ∃ F, kpair_sat_l(x,e,F)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨e,_,F,_,xe⟩ := (pr _).mp hx
    exact ⟨e,F,xe⟩
  case unique =>
    rintro x _ e b ⟨F,xe⟩ ⟨G,xb⟩
    exact (kpair_injective_l M xe xb).1
  case bound =>
    rintro x e hx ⟨F,xe⟩
    obtain_dep ⟨b,hb,G,_,xb⟩ := (pr _).mp hx
    exact (kpair_injective_l M xb xe).1 ▸ hb
  obtain_dep ⟨B,words⟩ := tr_space_l pairs zf reg.1.1 X
  obtainₛ U,un := ⟪B ∪ X⟫
  obtainₛ L,_gr,legal := ⟪s,x ∈ U | ∃ θ ∈ k,
    Formula.satisfies_isFunctionFromTo_iff(s,θ,X) ∧ diagramCone_sat_l(I,D,E,C,θ,s,x)⟫ using pairs
  refine ⟨X,R,L,fr,?_,read,?_⟩
  · intro x
    refine (pr x).trans ?_
    simp only [tree]
    exact Iff.rfl
  intro s θ hθ fs x
  refine (legal _ _).trans ⟨?_,?_⟩
  · rintro ⟨_,_,η,_,g,c⟩
    exact g.2.1.eq Z.1 fs.2.1 ▸ c
  intro c
  have hx : M.mem x X := by
    obtain_dep ⟨e,he,F,xe,ff,_⟩ := c.1
    exact (pr _).mpr ⟨e,he,F,(tree _).mpr ⟨θ,hθ,ff⟩,xe⟩
  exact ⟨(un _).mpr (.inl ((words _).mpr ⟨θ,hθ,fs⟩)),(un _).mpr (.inr hx),θ,hθ,fs,c⟩

variable (space : ∀ x, M.mem x X ↔ ∃ e, M.mem e I ∧ ∃ F, Tr_node_d pairs k D F ∧ KPair_d M x e F)
    (read : ∀ x e, ent x e R ↔ M.mem x X ∧ ∃ F, KPair_d M x e F)
    (moves : ∀ s θ, M.mem θ k → fn s θ X → ∀ x, ent s x L ↔ DiagramCone_d pairs I D E C θ s x)

include reg moves in
theoremₛ run_diagram (r : LegalRun_d pairs k X L s) (fs : fn s θ X) :
    DiagramRun_d pairs I D E C θ s := by
  obtain_dep ⟨η,hη,g⟩ := r.1
  obtain rfl := g.2.1.eq Z.1 fs.2.1
  refine ⟨⟨reg.1.1.mem hη,fs.1,fs.2.1⟩,?_⟩
  intro j x jx
  obtain_dep ⟨t,ts,ft,tx⟩ := r.2 _ _ jx
  have jk := reg.1.1.transitive _ hη _ (fs.input_mem_of_pairMember jx)
  exact ⟨t,⟨ft.1.1,fun i y =>
    ⟨fun iy => ⟨ft.input_mem_of_pairMember iy,run_inclusion ts iy⟩,
    fun h => run_agree Z ft fs ts h.1 h.2⟩⟩,(moves _ _ jk ft x).mp tx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
