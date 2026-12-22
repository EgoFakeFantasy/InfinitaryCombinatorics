import Formalizations.UniversalNull.NamedFibres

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (named : NamedPoints_d M D N) (he : M.mem e D) (hd : M.mem d D)
    (src : BooleanZF.Cba_d pairs X T z) (dst : BooleanZF.Boolean_d pairs Y L o)
    (left : TaggedTop_d pairs d V X T z Φ) (right : TaggedTop_d pairs e V Y L o Ψ)
    (hom : BooleanZF.Cbh_d pairs X T z Y L o F)
    (mono : ∀ x y t, ent x t F → ent y t F → x = y)

variable (M : Structure.{u}) in
set_predicate PreservesNames_d / preservesNames_m (N Φ Ψ F) in M :=
  ⟪∀ p x y q, entry_sat_l(p,x,Φ) → entry_sat_l(x,y,F) → entry_sat_l(q,y,Ψ) →
      retains_sat_l(N,q,p)⟫

variable (keep : PreservesNames_d M N Φ Ψ F)

include left right hom mono keep in
theoremₛ retained_value (px : ent p x Φ) :
    ∃ q y, M.mem q e ∧ Retains_d M N q p ∧ ent x y F ∧ ent q y Ψ := by
  obtain_dep ⟨y,hy,xy⟩ := hom.function.2.2 x (left.1.1.output_mem_of_pairMember px)
  have ne : y ≠ o := fun eq => left.2.1 _ _ px (mono x z y xy (eq.symm ▸ hom.zero))
  obtain_dep ⟨q,qy⟩ := right.2.2.1 y hy ne
  exact ⟨q,y,right.1.1.input_mem_of_pairMember qy,keep _ _ _ _ px xy qy,xy,qy⟩

include named he hd left right hom mono keep in
theoremₛ retained_image (hp : M.mem p d) (hq : M.mem q e) (qp : Retains_d M N q p) :
    ∃ x y, ent p x Φ ∧ ent x y F ∧ ent q y Ψ := by
  obtain_dep ⟨x,_,px⟩ := left.1.1.2.2 _ hp
  obtain_dep ⟨r,y,hr,rp,xy,ry⟩ := retained_value Z left right hom mono keep px
  obtain rfl := retained_unique named he hd hr hq hp rp qp
  exact ⟨x,y,px,xy,ry⟩

include named he hd src dst left right hom mono keep in
theoremₛ boolean_arrow : NamedArrow_d M V N e d := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain_dep ⟨x,_,px⟩ := left.1.1.2.2 _ hp
    obtain_dep ⟨q,y,hq,qp,_⟩ := retained_value Z left right hom mono keep px
    exact ⟨q,hq,qp⟩
  · intro p hp q hq r hr t ht rp tq
    obtain_dep ⟨a,b,pa,ab,rb⟩ := retained_image Z named he hd left right hom mono keep hp hr rp
    obtain_dep ⟨x,y,qx,xy,ty⟩ := retained_image Z named he hd left right hom mono keep hq ht tq
    refine ⟨fun pq => (right.2.2.2 _ _ _ _ rb ty).mpr (hom.toBh_d.mono_l pairs src.toBoolean_d
      dst ab xy ((left.2.2.2 _ _ _ _ pa qx).mp pq)),?_⟩
    intro cmp
    obtain_dep ⟨c,⟨hc,nc,cb⟩,cy⟩ := (tag_map Z right (fun _ h => proper Z h) rb ty).mp cmp
    obtain_dep ⟨l,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom src dst hc
    exact (tag_map Z left (fun _ h => proper Z h) pa qx).mpr
      ⟨l,⟨adj.2.1,adj.positive_l pairs src.toBoolean_d dst hom.zero nc,(adj.2.2 _ _ ab).mp cb⟩,
        (adj.2.2 _ _ xy).mp cy⟩
  intro r hr
  obtain_dep ⟨y,hy,ry⟩ := right.1.1.2.2 _ hr
  obtain_dep ⟨x,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom src dst hy
  have nx := adj.positive_l pairs src.toBoolean_d dst hom.zero (right.2.1 _ _ ry)
  obtain_dep ⟨q,qx⟩ := left.2.2.1 x adj.2.1 nx
  refine ⟨q,left.1.1.input_mem_of_pairMember qx,?_⟩
  intro p hp pq t ht tp
  obtain_dep ⟨a,b,pa,ab,tb⟩ := retained_image Z named he hd left right hom mono keep hp ht tp
  have ha := left.1.1.output_mem_of_pairMember pa
  exact (tag_map Z right (fun _ h => proper Z h) ry tb).mpr
    ((badj_cmp_l zf src.toBoolean_d dst hom.toBh_d adj ab).mpr
      ⟨a,⟨ha,left.2.1 _ _ pa,(left.2.2.2 _ _ _ _ pa qx).mp pq⟩,src.order.refl _ ha⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
