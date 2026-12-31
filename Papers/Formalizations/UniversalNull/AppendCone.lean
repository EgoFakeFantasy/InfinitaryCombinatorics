import Formalizations.UniversalNull.DiagramRun
import Formalizations.UniversalNull.CompletedLeg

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

variable (graph : ∀ f, M.mem f D → M.IsSetRelation pairs f)
    (edge : ∀ i j f, DiagramMap_d M E i j f → M.mem f D ∧ ent j i Δ)
    (comp : ∀ i j l f g, DiagramMap_d M E i j f → DiagramMap_d M E j l g →
      ∃ h, DiagramMap_d M E i l h ∧ Composite_d M f g h)

variable (M : Structure.{u}) in
set_predicate NextCell_d / nextCell_m (D G j f i h) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Formula.satisfies_extensionalEq_iff_eq(h,f)) ∨
    (i ∈ j ∧ h ∈ D ∧ ∃ g, entry_sat_l(i,g,G) ∧ composite_sat_l(g,f,h))⟫

include graph edge comp in
theoremₛ append_cone (line : DiagramRun_d pairs I D E C θ s)
    (hj : M.mem j θ) (last : ∀ l, M.mem l θ → l = j ∨ M.mem l j)
    (vj : RunAt_d M s j e G) (a : DiagramMap_d M E e b f) :
    ∃ F, fn F θ D ∧ FacesInto_d M θ s E b F ∧ ent j f F := by
  obtain ⟨_,fg,faces⟩ := cone_at Z line vj
  have hf := (edge _ _ _ a).1
  obtainₛ F,ff,read := ⟪i ∈ θ ↦ h ∈ D | nextCell_sat_l(D,G,j,f,i,h)⟫ using pairs
  case total =>
    intro i hi
    rcases last i hi with rfl | ij
    · exact ⟨f,.inl ⟨rfl,rfl⟩⟩
    obtain_dep ⟨c,S,g,_,ig,map,_⟩ := faces _ ij
    obtain_dep ⟨h,bh,gh⟩ := comp _ _ _ _ _ map a
    exact ⟨h,.inr ⟨ij,(edge _ _ _ bh).1,g,ig,gh⟩⟩
  case unique =>
    intro i hi h h' u v
    rcases u with ⟨rfl,rfl⟩ | ⟨ij,hd,g,ig,gh⟩
    · exact v.elim (fun p => p.2.symm) (fun p => (KP.mem_irrefl_d kp _ p.1).elim)
    rcases v with ⟨rfl,rfl⟩ | ⟨_,hd',g',ig',gh'⟩
    · exact (KP.mem_irrefl_d kp _ ij).elim
    obtain rfl := fg.1.2 _ _ _ ig ig'
    exact (graph _ hd).eq_of_pairMember_iff Z.1 (graph _ hd') fun x y =>
      (gh _ _).trans (gh' _ _).symm
  case bound =>
    intro i h _ u
    exact u.elim (fun p => p.2.symm ▸ hf) (fun p => p.2.1)
  have jf := (read j f).mpr ⟨hj,.inl ⟨rfl,rfl⟩⟩
  have tri : RowTriangle_d M j G f F := by
    intro i ij g h ig ih
    rcases ((read _ _).mp ih).2 with ⟨rfl,_⟩ | ⟨_,_,g',ig',gh⟩
    · exact (KP.mem_irrefl_d kp _ ij).elim
    obtain rfl := fg.1.2 _ _ _ ig ig'
    exact gh
  refine ⟨F,ff,?_,jf⟩
  intro i hi
  rcases last _ hi with rfl | ij
  · exact ⟨e,G,f,vj,jf,a,tri⟩
  obtain_dep ⟨c,S,g,vi,ig,map,old⟩ := faces _ ij
  obtain_dep ⟨h,bh,gh⟩ := comp _ _ _ _ _ map a
  refine ⟨c,S,h,vi,(read _ _).mpr ⟨hi,.inr ⟨ij,(edge _ _ _ bh).1,g,ig,gh⟩⟩,bh,?_⟩
  intro l li r t lr lt
  have lj := (line.1.1.mem hj).transitive _ ij _ li
  obtain_dep ⟨q,_,lq⟩ := fg.2.2 _ lj
  exact postcompose (old _ li _ _ lr lq) gh (tri _ lj _ _ lq lt)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
