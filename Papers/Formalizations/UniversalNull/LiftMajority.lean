import Formalizations.UniversalNull.MajorityOver
import Formalizations.UniversalNull.WitnessApart
import Formalizations.UniversalNull.OrbitProduct
import Formalizations.UniversalNull.BitSplit

/-! Lift a majority through an arbitrary projected base change and cut
the event by the chosen target column. Only the projected condition is tested below. -/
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
variable {Φ Ψ π Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (proj : ProjectSection_d pairs B R B₀ R₀ π Δ)
open Prefix

include Z hw py onto stage old path proj in
theoremₛ lift_majority (xx : ent X x g) (box : DyadicBox_d M w P U)
    (pi : ent p i π) (pv : ent p v Φ) (cut : Meet_d pairs D V x v Y)
    (majority : HasMajority_d M B₀ R₀ b₀ w X U i) :
    HasMajority_d M B R b w Y U p := by
  have tmp := stage
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,alg,_,_,_,cols,_⟩ := tmp
  have tmp := old
  obtain_dep ⟨ord₀,_⟩ := tmp
  obtain_dep ⟨a,ha,ai,ma⟩ := majority
  obtain_dep ⟨d,hd,dp,da⟩ := proj.1.2.2.2 _ _ pi _ ha ai
  obtain_dep ⟨Ω,gen,gd⟩ := internal_generic_l ord enum onto hd (Insertion.proper Z hd)
  have gp := gen.upward _ _ gd (cols.input_mem_of_pairMember pv) dp
  have gb := gen.upward _ _ gd hb (top _ hd)
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  have nat := (checked_law Z ez ι inj all hw py).1
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have rand := read_full_random Z ord gen ι hw py names inj all hb gb va vt vp
  have maj := majority_over Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat rand
    old proj.1 proj.2 path xx box ⟨a,⟨ha,d,a,gd,da,ord₀.refl a ha⟩,ma⟩
  have hx := path.1.function.output_mem_of_pairMember xx
  have hv := cols.output_mem_of_pairMember pv
  obtain_dep ⟨s,sx,high⟩ := (witness_in_fiber Z ord step reg gen hx ι chk).mp maj
  have sv := (column_hits Z gen va vt gb stage pv s).mpr
    ⟨fiber_member Z ord step reg gen va gb hx sx,gp⟩
  have sy := (section_inter Z ord step big reg alg gen va vt gb rand.2.2.1 hx hv cut s).mpr ⟨sx,sv⟩
  obtain_dep ⟨r,gr,mr⟩ := (witness_in_fiber Z ord step reg gen cut.1 ι chk).mpr ⟨s,sy,high⟩
  obtain_dep ⟨q,gq,qp,qr⟩ := gen.directed _ _ gp gr
  have hq := (gen.proper _ gq).1
  exact ⟨q,hq,qp,witness_down ord (gen.proper _ gr).1 hq qr mr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
