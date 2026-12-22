import Formalizations.UniversalNull.GridCut

/-! The same completed product carries all intermediate cuts. Containment follows from factorization of the first projections. -/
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
variable {B₀ R₀ A₀ T₀ Φ Ψ B₁ B₂ : M.Domain}
variable (base : Cba_d pairs K R₀ o) (left : Old_d pairs K R₀ o B₀)
    (mid : Old_d pairs K R₀ o B₁) (sub : M.MemberSubset B₀ B₁)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Multiplied_d / multiplied_m (K R o D A B Q) in M using I₀ :=
  ⟪∃ H S u P V b p, orderPair_sat_l(R,o,B,K,P,V,b,H,S,u,p) ∧ productCut_sat_l(D,A,p,Q)⟫

include Z in
theoremₛ product_cut_mono (fp : fn p H B) (fg : fn g B U)
    (comp : Composite_d M p g r) (small : ProductCut_d M D A r X)
    (large : ProductCut_d M D A p Y) : M.MemberSubset X Y := by
  obtain_dep ⟨n,s,im⟩ := small
  obtain_dep ⟨m,l,out⟩ := large
  intro t ht
  obtain ⟨a,sat⟩ := (im _).mp ht
  refine (out _).mpr ⟨a,?_⟩
  intro x y i xi yi tx
  obtain_dep ⟨hx,h,b,j,xh,hj,ij⟩ := (l _ _).mp xi
  obtain_dep ⟨hy,k,c,u,yk,ku,iu⟩ := (l _ _).mp yi
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij iu
  obtain_dep ⟨v,_,jv⟩ := fg.2.2 _ (fp.output_mem_of_pairMember hj)
  obtain_dep ⟨d,dd⟩ := (pairs).total v b
  exact sat _ _ _ ((s _ _).mpr ⟨hx,h,b,v,xh,(comp _ _).mpr ⟨j,hj,jv⟩,dd⟩)
    ((s _ _).mpr ⟨hy,k,b,v,yk,(comp _ _).mpr ⟨j,ku,jv⟩,dd⟩) tx

include base left mid sub in
theoremₛ multiplied_mono (small : Multiplied_d pairs K R₀ o D A B₀ X)
    (large : Multiplied_d pairs K R₀ o D A B₁ Y) : M.MemberSubset X Y := by
  obtain_dep ⟨H,R,u,P,V,b,r,a,s⟩ := small
  obtain_dep ⟨H',R',u',B,J,c,p,d,l⟩ := large
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z a.2.1 d.2.1 base
  obtain_dep ⟨g,q⟩ := cut_adjoint Z base left mid sub a.1 d.1
  have comp := cut_adjoint_compose Z a.1 q d.2.2 a.2.2 (closed_algebra Z base left)
  exact product_cut_mono Z d.2.2.1.1 q.1.1 comp s l

include base left in
theoremₛ multiplied_unique (one : Multiplied_d pairs K R₀ o D A B₀ X)
    (two : Multiplied_d pairs K R₀ o D A B₀ Y) : X = Y := by
  have refl : M.MemberSubset B₀ B₀ := fun _ h => h
  exact Z.1.eq_of_same_members _ _ fun _ =>
    ⟨multiplied_mono Z base left left refl one two _,multiplied_mono Z base left left refl two one _⟩

include base in
theoremₛ multiplied_top (full : Multiplied_d pairs K R₀ o D A K X) : X = A := by
  obtain_dep ⟨H,R,u,P,V,b,r,one,n,drop,im⟩ := full
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z one.1 one.2.1 base
  have copy x y (xy : ent x y r) : x = y := by
    refine cut_equal Z one.1 base (one.2.2.1.1.input_mem_of_pairMember xy)
      (one.2.2.1.1.output_mem_of_pairMember xy) ?_
    exact fun _ h => cut_below Z one.2.2 xy h
  have same x y (xy : ent x y n) : x = y := by
    obtain_dep ⟨_,h,a,i,xh,hi,yi⟩ := (drop _ _).mp xy
    obtain rfl := copy _ _ hi
    exact (pairs).unique xh yi
  refine Z.1.eq_of_same_members _ _ fun x => (im _).trans ⟨And.left,?_⟩
  exact fun h => ⟨h,fun y t i yi ti hy => ((same _ _ yi).trans (same _ _ ti).symm) ▸ hy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
