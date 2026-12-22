import Formalizations.UniversalNull.LayoutLift

/-! The set used as a fibre's formal zero must be outside the whole point order. No transitivity of the ambient model or external well-foundedness is used. -/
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

theoremₛ singleton_code (one : ∀ x, M.mem x p ↔ x = t) (pair : KPair_d M p i j) :
    i = j ∧ ∀ x, M.mem x t ↔ x = i := by
  obtain_dep ⟨s,v,hs,hv,hp⟩ := pair
  have st := (one s).mp ((hp s).mpr (.inl rfl))
  have vt := (one v).mp ((hp v).mpr (.inr rfl))
  subst s v
  exact ⟨((hs j).mp ((hv j).mpr (.inr rfl))).symm,hs⟩

include book tables col in
theoremₛ stage_not_point (ok : M.IsOrdinal k) (is' : ent i s K) : ¬ M.mem s B := by
  intro hs
  have hi := ((tables.hit _ _).mp is').1
  obtain_dep ⟨_,Y,_,_,_,_,_,_,⟨_,ic,_⟩,_,uy,_⟩ := (book.1 _).mp hi
  obtain_dep ⟨j,hj,x,_,_,⟨p,q,one,_,pair⟩⟩ := (tables.domain _).mp hs
  obtain_dep ⟨_,X,_,_,_,_,_,_,⟨b,jc,db⟩,_⟩ := (book.1 _).mp hj
  obtain_dep ⟨y,py⟩ := ((((tables.hit _ _).mp is').2 p).mp ((pair p).mpr (.inl rfl))).2
  have onlyI := (singleton_code one py).2
  have onlyB := (singleton_code onlyI jc).2
  obtain ⟨eq,onlyY⟩ := singleton_code onlyB ic
  have ob := ok.mem (col.1.output_mem_of_pairMember db)
  have yb := (onlyY Y).mpr eq.symm
  have uy' := (onlyY u).mp (ob.transitive _ yb _ uy)
  exact KP.mem_irrefl_d kp Y ((uy'.trans eq) ▸ uy)

include book tables col sys in
theoremₛ owner_order (ok : M.IsOrdinal k) (is' : ent i s K) : Cond_order_d M s R s := by
  have ord := sys.localOrder (tables.bij.1.1.output_mem_of_pairMember is')
  refine ⟨ord.refl,ord.trans,?_⟩
  intro p _ ps
  obtain_dep ⟨_,_,d,hd,_,sd,_⟩ := (tables.total _ _).mp ps
  exact (stage_not_point Z col book tables ok is' (sys.inside d hd s sd).1).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
