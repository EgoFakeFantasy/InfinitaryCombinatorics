import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.RandomSwap
import Formalizations.UniversalNull.SectionView

/-! Extend the flip identities from positive conditions and clopen tests to both complete copies, including their zero elements. -/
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

variable (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (back : ∀ x y v, ent x y g → ent x v Φ₂ → ent y v s)
    (flip : ∀ U i u v, ent U i Ψ → ent i u Φ₂ → ent U v Ψ₂ → ent u v s)

include hw py onto bs stage part stage₂ columns path sw back flip in
theoremₛ coordinate_swap :
    ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s := by
  obtain_dep ⟨D₀,V₀,z₀,ba,part₀⟩ := bs
  have gen := stage_generated Z hw py ba part₀ stage enum onto
  have col := positive_columns Z stage part
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage₂
  have old := columns.2.1
  have extend := columns.2.2.2.2.2
  have first x v i (xv : ent x v g) (xi : ent x i j) : ent v i s := by
    by_cases e : x = z
    · subst x
      obtain rfl := path.1.function.1.2 _ _ _ xv path.1.zero
      obtain rfl := old.function.1.2 _ _ _ xi old.zero
      exact sw.zero
    have hx := (part.1 _).mpr ⟨old.function.input_mem_of_pairMember xi,e⟩
    exact back x v i xv ((extend _ hx i).mpr xi)
  obtain_dep ⟨r,fr,chain⟩ := compose_graph Z old sw
  have right := compose_complete Z old sw chain fr
  have eq : g = r := by
    apply rigid_input Z gen alg path.1 right
    · intro p x px v xv
      obtain_dep ⟨i,u,pi,iu,xu⟩ := path.2.1 p x px
      have ie := col.1.2 _ _ _ pi px
      subst i
      have eu := path.1.function.1.2 _ _ _ xu xv
      subst u
      have hj := (extend _ (col.output_mem_of_pairMember pi) _).mp iu
      exact (chain _ _).mpr ⟨_,hj,back _ _ _ xv iu⟩
    intro U x ux v xv
    by_cases e : x = z
    · subst x
      exact (path.1.function.1.2 _ _ _ path.1.zero xv) ▸ right.zero
    obtain_dep ⟨a,ua,xa⟩ := path.2.2 U x ux
    have ev := path.1.function.1.2 _ _ _ xv xa
    subst v
    obtain_dep ⟨i,_,xi⟩ := old.function.2.2 _ (path.1.function.input_mem_of_pairMember xa)
    have hx := (part.1 _).mpr ⟨old.function.input_mem_of_pairMember xi,e⟩
    exact (chain _ _).mpr ⟨i,xi,flip _ _ _ _ ux ((extend _ hx i).mpr xi) ua⟩
  intro x v i xv xi
  obtain_dep ⟨u,xu,uv⟩ := (chain x v).mp (eq ▸ xv)
  exact ⟨first _ _ _ xv xi,old.function.1.2 _ _ _ xu xi ▸ uv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
