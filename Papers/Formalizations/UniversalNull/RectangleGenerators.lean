import Formalizations.UniversalNull.CoordinateSwap
import Formalizations.UniversalNull.DynkinAlgebra

/-! The intersections of the two complete coordinate images form a meet-closed family generating the whole second completion. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Samples.Pricing Samples.Average Samples.Mesh Samples.Disintegration Birth
variable {Q₂ X₃ u₂ a₂ Z₁ L₁ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (columns : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
    (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
    (nt : NamedCharge_d M w B R b K₂ H₂ z u)
    (nu : NamedCharge_d M w B R b D₂ V₂ z u₂)
    (view : NamedCompositeView Z (D := B) (V := R) b a δ u)
    (sect : SectionView Z stage.1 w b K₂ H₂ z X₂ u u₂)
local_alias "extB" => extension_l M zf B R B
local_alias "qv" => Qval_d M B R B
local_alias "exz" => preserves_zfc_l stage.1 Z
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "checkB" => fun Γ (e : M.Domain → (extB Γ).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M B R B Γ s (e x)

open Compression
include hw py onto stage part stage₂ columns path in
theoremₛ rectangle_generators :
    ∃ Q, M.MemberSubset Q D₂ ∧ StableMeets_d pairs D₂ V₂ Q ∧
      (∀ H, Old_d pairs D₂ V₂ z H → M.MemberSubset Q H → M.MemberSubset D₂ H) ∧
      ∀ d, M.mem d Q → ∃ x y v i, ent x v g ∧ ent y i j ∧ Meet_d pairs D₂ V₂ v i d := by
  have s := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,cl,_⟩ := s
  have gen := stage_generated Z hw py alg part stage₂ enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg₂,_,_,cl₂,col₂,_⟩ := stage₂
  have one := path.1
  have two := columns.2.1
  obtainₛ Q,cut := ⟪d ∈ D₂ | ∃ x y v i, entry_sat_l(x,v,g) ∧ entry_sat_l(y,i,j) ∧
    BooleanZF.meet_sat_d(D₂,V₂,v,i,d)⟫ using pairs
  have rect {x y v i d} (xv : ent x v g) (yi : ent y i j) (m : Meet_d pairs D₂ V₂ v i d) :=
    (cut d).mpr ⟨m.1,x,y,v,i,xv,yi,m⟩
  refine ⟨Q,fun _ h => ((cut _).mp h).1,?_,?_,fun _ h => ((cut _).mp h).2⟩
  · intro a ha b hb d m
    obtain_dep ⟨_,x,y,v,i,xv,yi,ma⟩ := (cut _).mp ha
    obtain_dep ⟨_,x',y',v',i',xv',yi',mb⟩ := (cut _).mp hb
    obtain_dep ⟨u,mu⟩ := alg.meet _ _ (one.function.input_mem_of_pairMember xv)
      (one.function.input_mem_of_pairMember xv')
    obtain_dep ⟨t,mt⟩ := alg.meet _ _ (two.function.input_mem_of_pairMember yi)
      (two.function.input_mem_of_pairMember yi')
    obtain_dep ⟨w,_,uw⟩ := one.function.2.2 _ mu.1
    obtain_dep ⟨l,_,tl⟩ := two.function.2.2 _ mt.1
    have wm := one.meet _ _ _ _ _ _ xv xv' uw mu
    have lm := two.meet _ _ _ _ _ _ yi yi' tl mt
    refine rect uw tl ⟨m.1,?_⟩
    intro c hc
    rw [m.2 _ hc,ma.2 _ hc,mb.2 _ hc,wm.2 _ hc,lm.2 _ hc]
    exact and_and_and_comm
  intro H old qh
  obtain_dep ⟨a,top⟩ := alg.imp _ _ alg.bot_mem alg.bot_mem
  obtain_dep ⟨u,hu,au⟩ := one.function.2.2 _ top.1
  obtain_dep ⟨t,ht,at'⟩ := two.function.2.2 _ top.1
  have full (b) (neg : Imp_d pairs D₂ V₂ z z b) x (hx : M.mem x D₂) :=
    (neg.2 x hx).mpr fun _ m => (meet_bounds_d pairs alg₂.order m).2
  apply gen.2.2.2 H old
  · intro p x hp _ px
    have hx := col₂.output_mem_of_pairMember px
    have xu := full u (one.neg _ _ _ _ one.zero au top) x hx
    exact qh x (rect au ((columns.2.2.2.2.2 _ hp x).mp px)
      (meet_comm_d pairs (meet_of_le_l pairs alg₂.order hx hu xu)))
  intro U x ux
  obtain_dep ⟨y,_,uy⟩ := cl.1 U (cl₂.2 _ _ ux).1
  obtain_dep ⟨v,uv,yv⟩ := path.2.2 _ _ uy
  have eq := (cl₂.2 _ _ uv).2.2.1 _ ux
  subst v
  have hx := one.function.output_mem_of_pairMember yv
  have xt := full t (two.neg _ _ _ _ two.zero at' top) x hx
  exact qh x (rect yv at' (meet_of_le_l pairs alg₂.order hx ht xt))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
