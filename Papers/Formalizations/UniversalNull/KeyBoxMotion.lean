import Formalizations.UniversalNull.KeyDecoding
import Formalizations.UniversalNull.TapeMotion

/-! After restriction to the key box, the image of an arbitrary tape test under the tensor action is the corresponding key test. -/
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
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable (small : fin Ω) (subΩ : M.MemberSubset Ω w) (idx : TapeIndex_d M w Ω Ω₀)
local_alias "bit" => fun c i j => Bit_d M Ω₀ c i w j
local_alias "sum" => M.IsOrdinalAddition pairs
variable (shift : KeyShift_d pairs w Ω Ω₀ g)
variable (box : KeyCylinder_d M w P Ω Ω₀ U)
    (fix : FixesKeys_d M σ) (act : UnaryAction_d pairs w P σ τ)
    (ten : Prefix.Tensor_d pairs w P Ω Ω₀ τ α)
    (ch : Channel_d pairs w Ω₀ w i h)

include hw py subΩ idx shift box fix act ten in
theoremₛ box_pre : Pre_d M P α U U := by
  intro x
  constructor
  · intro hx
    have px := ((box _).mp hx).1
    obtain_dep ⟨y,_,xy⟩ := ten.1.2.2 _ px
    exact ⟨px,y,(tensor_keeps_box Z hw py subΩ idx shift box fix act ten xy).mp hx,xy⟩
  rintro ⟨_,y,hy,xy⟩
  exact (tensor_keeps_box Z hw py subΩ idx shift box fix act ten xy).mpr hy

include hw py subΩ idx shift box fix act ten ch in
theoremₛ box_transfer (fp : Pieces_d pairs w P X n σ) (hi : M.mem i Ω)
    (event : KeyEvent_d M P i σ A T)
    (one : BitPull_d M w P h A Y) (two : BitPull_d M w P h T W)
    (first : BitPull_d M w P g Y Q) (second : BitPull_d M w P g W O)
    (front : Pre_d M P α N Q) (twin : ∃ r, Twin_d pairs w P α r) :
    ∀ y, M.mem y U → (M.mem y N ↔ M.mem y O) := by
  intro y hy
  have yp := ((box _).mp hy).1
  obtain_dep ⟨b',twin⟩ := twin
  obtain_dep ⟨x,xp,yx⟩ := twin.2.1.2.2 _ yp
  have xy := (twin.2.2.1 _ _).mpr yx
  have hx := (tensor_keeps_box Z hw py subΩ idx shift box fix act ten xy).mpr hy
  obtain_dep ⟨u,xu⟩ := bit_read Z shift.1.1 x
  obtain_dep ⟨v,yv⟩ := bit_read Z shift.1.1 y
  obtain_dep ⟨a,ua⟩ := bit_read Z ch.1.1 u
  obtain_dep ⟨b,vb⟩ := bit_read Z ch.1.1 v
  have ha := (py _).mpr ua.1
  have hb := (py _).mpr vb.1
  have point := tensor_decodes Z hw py subΩ idx shift box act ten xy hx hy xu yv hi ha hb
    (fun _ hl _ lk => ua.2 _ _ ((ch.2 _ _).mpr ⟨hl,lk⟩))
    (fun _ hl _ lk => vb.2 _ _ ((ch.2 _ _).mpr ⟨hl,lk⟩))
  rw [← read_pre Z ten.1 front xy,bit_hit Z shift.1.1 first xp xu,bit_hit Z shift.1.1 second yp yv,
    bit_hit Z ch.1.1 one ((py _).mpr xu.1) ua,bit_hit Z ch.1.1 two ((py _).mpr yv.1) vb]
  refine ⟨?_,fun e => (event _).mpr ⟨ha,b,e,point⟩⟩
  intro e
  obtain_dep ⟨_,r,hr,ar⟩ := (event _).mp e
  exact (Prefix.point_unique Z fp ar point).2 ▸ hr

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
