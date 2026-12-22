import Formalizations.UniversalNull.CompletionPath
import Formalizations.UniversalNull.ProductPaths
import Formalizations.UniversalNull.AmbientPaths

/-! Common products preserve the state square for the precise complete subalgebra obtained by multiplying a retained cut. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable {B₀ R₀ A₀ T₀ Φ Ψ : M.Domain}
variable (base : Cba_d pairs K R₀ o) (left : Old_d pairs K R₀ o B₀)
    (src : OrderPair_d pairs R₀ o B₀ K B J b H R u p)
    (oa : Cond_order_d M A S A) (small : Projection_d pairs B J U T g)
    (other : Projection_d pairs A S U T q) (offer : Section_d pairs A S U T q m)
    (big : Projection_d pairs H R U T r) (co : Composite_d M p g r)
    (grid : Grid_d M H R A S r q D V)
    (pr : Projection_d pairs D V H R j)
    (fst : ∀ x h, ent x h j ↔ M.mem x D ∧ ∃ a, KPair_d M x h a)
    (alg : Cba_d pairs A₀ T₀ z) (ro : Regular_d M D V A₀ T₀ z)
    (col : ColumnMap_d pairs K R₀ o A₀ T₀ z j Φ)
    (hom : Cbh_d pairs K R₀ o A₀ T₀ z Φ)

variable (M : Structure.{u}) in
set_predicate ProductCut_d / productCut_m (D A p Q) in M :=
  ⟪∃ n, onFirst_sat_l(D,p,n) ∧ image_sat_l(A,n,Q)⟫

include hw base left src oa small other offer big co grid pr fst alg ro col hom in
theoremₛ grid_cut (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Q, Old_d pairs A₀ T₀ z Q ∧ ProductCut_d M D A₀ p Q ∧
      PathMap_d pairs w R₀ o B₀ K T₀ z Q A₀ Φ := by
  have ob := part_order Z base left.1 src.1.1
  have oh := part_order Z base (fun _ h => h) src.2.1.1
  obtain_dep ⟨P,s,id⟩ := src.2.2.2
  obtain_dep ⟨L,W,mid⟩ := make_grid Z B J A S g q
  obtain_dep ⟨I,N,c,n,F,_,fi,l,_,fnN,r,bc,hc,high,pn,sn,drop,_,proj,up,sq,_⟩ :=
    common_product Z hw oh ob oa src.2.2.1 small other co mid grid enum onto
      src.1.2.2.1 src.1.2.2.2 big s offer
  have od := Insertion.order Z grid oh oa
  have ol := Insertion.order Z mid ob oa
  obtain_dep ⟨Q,_,img,old⟩ := complete_coordinate Z od ol pn ro alg
  obtain_dep ⟨a,pa,read⟩ := Insertion.first Z small other mid
  have face : LimitFace_d pairs B J b H R p L W D V n I N := by
    refine ⟨ob,oh,src.2.2.1,src.1.2.2.1,src.1.2.2.2,⟨a,pa,l _ read⟩,⟨j,pr,r _ fst⟩,?_⟩
    intro x y i t xy xi yt
    obtain_dep ⟨d,_,di⟩ := fi.2.2 _ (src.2.2.1.1.output_mem_of_pairMember xi)
    exact pn.1.1.2 _ _ _ (proj _ _ _ _ xi xy di) yt ▸ di
  refine ⟨Q,old,⟨n,drop,img⟩,completion_path Z hw ol od pn sn img old hc high face bc sq
    base left src alg ro col hom ⟨pr,r _ fst⟩ ?_ enum onto⟩
  intro i d x id' dx
  obtain_dep ⟨y,_,iy⟩ := fnN.2.2 _ (src.2.1.1.1 _ |>.mpr (by
    obtain ⟨hi,ne⟩ := (src.1.1.1 _).mp (fi.input_mem_of_pairMember id')
    exact ⟨left.1 _ hi,ne⟩))
  have ii := (id _ _).mpr ⟨fi.input_mem_of_pairMember id',rfl⟩
  exact sn.1.1.2 _ _ _ (up _ _ _ _ ii id' iy) dx ▸ iy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
