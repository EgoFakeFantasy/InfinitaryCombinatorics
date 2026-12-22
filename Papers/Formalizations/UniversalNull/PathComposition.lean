import Formalizations.UniversalNull.PathMap

/-! The composite on the whole algebra induces the composites on both rows of each marked square. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (big : Cba_d pairs H' T' z') (left' : Old_d pairs H' T' z' Q')
    (mid' : Old_d pairs H' T' z' A') (sub' : M.MemberSubset Q' A')
    (hom : Cbh_d pairs H T z H' T' z' F)
    (inj : ∀ x y t, ent x t F → ent y t F → x = y)

include Z in
theoremₛ concatenate_sections (p : Projection_d pairs C S D V f)
    (l : Section_d pairs C S D V f L) (q : Projection_d pairs U R C S g)
    (i : Section_d pairs U R C S g I) :
    ∃ J, Composite_d M L I J ∧ ∃ h, Projection_d pairs U R D V h ∧
      Section_d pairs U R D V h J := by
  obtainₛ J,fj,read := ⟪I ∘ L⟫ via l.1, i.1
  have along : Composite_d M L I J := fun x y =>
    (read _ _).trans ⟨And.right,fun a => ⟨l.1.input_mem_of_pairMember a.choose_spec.1,a⟩⟩
  obtain_dep ⟨h,r,comp⟩ := Insertion.compose Z q p
  refine ⟨J,along,h,r,fj,?_,?_⟩
  · intro x y xy
    obtain_dep ⟨t,xt,ty⟩ := (along _ _).mp xy
    exact (comp _ _).mpr ⟨t,i.2.1 _ _ ty,l.2.1 _ _ xt⟩
  intro x a b y xa by'
  obtain_dep ⟨s,xs,sa⟩ := (comp _ _).mp xa
  obtain_dep ⟨t,bt,ty⟩ := (along _ _).mp by'
  exact (i.2.2 _ _ _ _ xs ty).trans (l.2.2 _ _ _ _ sa bt)

include Z in
theoremₛ concatenate_traces (first : ∀ x y, ent x y L ↔ M.mem x D ∧ ent x y F)
    (second : ∀ x y, ent x y I ↔ M.mem x C ∧ ent x y G)
    (toC : fn L D C) (comp : Composite_d M F G K) (part : Composite_d M L I J) :
    ∀ x y, ent x y J ↔ M.mem x D ∧ ent x y K := by
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨t,xt,ty⟩ := (part _ _).mp xy
    exact ⟨toC.input_mem_of_pairMember xt,(comp _ _).mpr
      ⟨t,((first _ _).mp xt).2,((second _ _).mp ty).2⟩⟩
  rintro ⟨hx,xy⟩
  obtain_dep ⟨t,xt,ty⟩ := (comp _ _).mp xy
  have one := (first _ _).mpr ⟨hx,xt⟩
  exact (part _ _).mpr ⟨t,one,(second _ _).mpr ⟨toC.output_mem_of_pairMember one,ty⟩⟩

include hw big left' mid' sub' in
theoremₛ path_composition (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (target : Cba_d pairs X W o)
    (live : ∃ p, M.mem p H' ∧ p ≠ z')
    (first : PathMap_d pairs w T z Q A T' z' Q' A' F)
    (second : PathMap_d pairs w T' z' Q' A' W o X Y G)
    (comp : Composite_d M F G K) :
    PathMap_d pairs w T z Q A W o X Y K := by
  intro D V b C S c f D₂ V₂ b₂ C₂ S₂ c₂ f₂ src dst
  obtain_dep ⟨D₁,V₁,b₁,C₁,S₁,c₁,f₁,midpair⟩ := order_pair Z big left' mid' sub' live
  obtain_dep ⟨L,I,l,i,face₁,sq⟩ := first _ _ _ _ _ _ _ _ _ _ _ _ _ _ src midpair
  obtain_dep ⟨L',I',l',i',face₂,sq'⟩ := second _ _ _ _ _ _ _ _ _ _ _ _ _ _ midpair dst
  obtain_dep ⟨od,oc,pr,hb,top,⟨p,lp,low⟩,⟨q,ip,up⟩,one⟩ := face₁
  obtain_dep ⟨od₁,_,pr₁,hb₁,top₁,⟨p',lp',low'⟩,⟨q',ip',up'⟩,two⟩ := face₂
  obtain_dep ⟨J,bottom,base⟩ := concatenate_sections Z lp low lp' low'
  obtain_dep ⟨N,above,high⟩ := concatenate_sections Z ip up ip' up'
  have od₂ := part_order Z target (fun _ h => h) dst.1.1
  have price := square_chain Z hw od hb top od₁ lp low hb₁ top₁ enum onto od₂ lp' low'
    dst.1.2.2.1 dst.1.2.2.2 sq sq' bottom above
  refine ⟨J,N,concatenate_traces Z l l' low.1 comp bottom,concatenate_traces Z i i' up.1 comp above,
    ⟨od,oc,pr,hb,top,base,high,?_⟩,price⟩
  intro x y m n xy xm yn
  obtain_dep ⟨t,xt,ty⟩ := (above _ _).mp xy
  obtain_dep ⟨j,_,tj⟩ := pr₁.1.2.2 _ (up.1.output_mem_of_pairMember xt)
  exact (bottom _ _).mpr ⟨j,one _ _ _ _ xt xm tj,two _ _ _ _ ty tj yn⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
