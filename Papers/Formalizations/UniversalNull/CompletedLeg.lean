import Formalizations.UniversalNull.CompleteProjection
import Formalizations.UniversalNull.ThreadLeg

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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CompletedLeg_d / completedLeg_m (θ E A X X₀ Φ i L) in M using I₀ :=
  ⟪∃ I D V, threadLeg_sat_l(θ,E,A,X,i,I) ∧ orderAt_sat_l(E,i,D,V) ∧
    Formula.satisfies_isFunctionFromTo_iff(L,D,X₀) ∧ composite_sat_l(I,Φ,L)⟫

theoremₛ same_completed_leg (a : CompletedLeg_d pairs θ E A X X₀ Φ i L)
    (b' : CompletedLeg_d pairs θ E A X X₀ Φ i I) : L = I := by
  obtain_dep ⟨_,_,_,l,_,fl,cl⟩ := a
  obtain_dep ⟨_,_,_,m,_,fm,cm⟩ := b'
  obtain rfl := same_leg Z l m
  exact fl.1.1.eq_of_pairMember_iff Z.1 fm.1.1 fun p x => (cl _ _).trans (cm _ _).symm

theoremₛ postcompose (first : Composite_d M f g h) (left : Composite_d M g I J)
    (right : Composite_d M h I L) : Composite_d M f J L := by
  intro p x
  constructor
  · intro px
    obtain_dep ⟨t,pt,tx⟩ := (right _ _).mp px
    obtain_dep ⟨s,ps,st⟩ := (first _ _).mp pt
    exact ⟨s,ps,(left _ _).mpr ⟨t,st,tx⟩⟩
  rintro ⟨s,ps,sx⟩
  obtain_dep ⟨t,st,tx⟩ := (left _ _).mp sx
  exact (right _ _).mpr ⟨t,(first _ _).mpr ⟨s,ps,st⟩,tx⟩

include line

theoremₛ completed_leg_path (hj : M.mem j θ) (ij : M.mem i j) (a : PriceLink_d M A i j f L)
    (b' : CompletedLeg_d pairs θ E A X X₀ Φ j I) (d : CompletedLeg_d pairs θ E A X X₀ Φ i J) :
    Composite_d M L I J := by
  obtain_dep ⟨_,_,_,bj,_,_,cl⟩ := b'
  obtain_dep ⟨_,_,_,di,_,_,cr⟩ := d
  exact postcompose (leg_composite Z line hj ij a bj di) cl cr

include high up

theoremₛ completed_leg (hi : M.mem i θ) : ∃ L, CompletedLeg_d pairs θ E A X X₀ Φ i L := by
  obtain_dep ⟨I,v⟩ := thread_leg Z line high hi
  obtain_dep ⟨D,V,e,fi⟩ := v.1
  obtainₛ L,fl,read := ⟪Φ ∘ I⟫ via fi, up.2.2.2.1
  refine ⟨L,I,D,V,v,e,fl,?_⟩
  intro p x
  exact (read _ _).trans ⟨And.right,fun ⟨y,py,yx⟩ => ⟨fi.input_mem_of_pairMember py,y,py,yx⟩⟩

include upper in
theoremₛ completed_leg_section (hi : M.mem i θ) (e : OrderAt_d M E i D V)
    (a : CompletedLeg_d pairs θ E A X X₀ Φ i L) :
    ∃ f, Projection_d pairs X₀ R₀ D V f ∧ Section_d pairs X₀ R₀ D V f L := by
  obtain_dep ⟨I,_,_,leg,u,fl,comp⟩ := a
  obtain ⟨rfl,rfl⟩ := same_order_at Z line e u
  obtain_dep ⟨g,pg,sc⟩ := leg_section Z line high hi e leg
  exact complete_leg Z up high.2.2 pg sc (upper _ hi _ _ e) comp fl

theoremₛ completed_leg_dense (hy : M.mem y X₀) :
    ∃ i, M.mem i θ ∧ ∃ L p x, CompletedLeg_d pairs θ E A X X₀ Φ i L ∧ ent p x L ∧ ent x y R₀ := by
  obtain_dep ⟨r,x,rx,xy⟩ := open_part_dense Z up hy
  obtain_dep ⟨i,hi,I,p,a,pr⟩ := leg_covers Z line high (up.2.2.2.1.input_mem_of_pairMember rx)
  obtain_dep ⟨L,leg⟩ := completed_leg Z line high up hi
  obtain_dep ⟨_,_,_,b',_,_,comp⟩ := (show CompletedLeg_d pairs θ E A X X₀ Φ i L from leg)
  obtain rfl := same_leg Z a b'
  exact ⟨i,hi,L,p,x,leg,(comp _ _).mpr ⟨r,pr,rx⟩,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
