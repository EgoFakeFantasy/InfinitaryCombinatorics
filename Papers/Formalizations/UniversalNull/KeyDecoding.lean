import Formalizations.UniversalNull.KeyCylinder
import Formalizations.UniversalNull.TensorTape
import Formalizations.UniversalNull.KeyChart
import Formalizations.UniversalNull.UnaryAction

/-! The global diagonal map preserves the prescribed-key box under every key-fixing label. Decoding its tapes gives exactly the point action at the corresponding key. -/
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

include hw py subΩ idx shift box in
theoremₛ box_codes (hx : M.mem x P) :
    M.mem x U ↔ ∀ c, M.mem c Ω → ∀ a, M.mem a P → Tape_d M w Ω₀ c w x a →
      ∃ b, M.mem b P ∧ Unary_d pairs w c b a := by
  constructor
  · intro hu c hc a _ xa
    obtain_dep ⟨y,xy⟩ := bit_read Z shift.1.1 x
    obtain_dep ⟨b,hb,yb⟩ := read_track Z py idx c y
    exact ⟨b,hb,strip_tape Z hw subΩ idx shift box hu xy hc xa yb⟩
  intro codes
  refine (box _).mpr ⟨hx,?_⟩
  intro c hc i hi pre j ij
  obtain_dep ⟨a,ha,xa⟩ := read_track Z py idx c x
  obtain_dep ⟨b,_,n,_,sn,att⟩ := codes _ hc _ ha xa
  have hin : M.mem i n := (sn _).mpr (pre.elim Or.inl (fun e => Or.inr (e ▸ fun _ => Iff.rfl)))
  exact (xa _ hi _ ij).trans (att.1 _ hin).symm

include hw py fix act in
theoremₛ unary_keeps_code (hc : M.mem c w) (ab : ent a b τ) :
    (∃ x, M.mem x P ∧ Unary_d pairs w c x a) ↔ (∃ y, M.mem y P ∧ Unary_d pairs w c y b) := by
  rcases act.2 _ _ ab with ⟨rfl,rfl⟩ | ⟨i,hi,j,hj,x,hx,y,hy,xa,yb,pt⟩
  · exact Iff.rfl
  have eq := fix _ _ _ _ pt
  subst j
  constructor
  · rintro ⟨u,hu,ua⟩
    exact ⟨y,hy,(unary_decode Z hw py hi hc hx hu xa ua).1 ▸ yb⟩
  rintro ⟨v,hv,vb⟩
  exact ⟨x,hx,(unary_decode Z hw py hi hc hy hv yb vb).1 ▸ xa⟩

include hw py subΩ idx shift box fix act ten in
theoremₛ tensor_keeps_box (xy : ent x y α) : M.mem x U ↔ M.mem y U := by
  rw [box_codes Z hw py subΩ idx shift box (ten.1.input_mem_of_pairMember xy),
    box_codes Z hw py subΩ idx shift box (ten.1.output_mem_of_pairMember xy)]
  constructor
  · intro codes c hc b hb yb
    obtain_dep ⟨a,ha,xa⟩ := read_track Z py idx c x
    exact (unary_keeps_code Z hw py fix act (subΩ _ hc)
      (ten.2 _ _ xy _ hc _ ha _ hb xa yb)).mp (codes _ hc _ ha xa)
  intro codes c hc a ha xa
  obtain_dep ⟨b,hb,yb⟩ := read_track Z py idx c y
  exact (unary_keeps_code Z hw py fix act (subΩ _ hc)
    (ten.2 _ _ xy _ hc _ ha _ hb xa yb)).mpr (codes _ hc _ hb yb)

include hw py subΩ idx shift box act ten in
theoremₛ tensor_decodes (xy : ent x y α) (hx : M.mem x U) (hy : M.mem y U)
    (xu : BitRead_d M w g x u) (yv : BitRead_d M w g y v)
    (hi : M.mem i Ω) (ha : M.mem a P) (hb : M.mem b P)
    (ua : Tape_d M w Ω₀ i w u a) (vb : Tape_d M w Ω₀ i w v b) :
    Prefix.Point_d M σ i a i b := by
  obtain_dep ⟨p,hp,xp⟩ := read_track Z py idx i x
  obtain_dep ⟨q,hq,yq⟩ := read_track Z py idx i y
  have ap := strip_tape Z hw subΩ idx shift box hx xu hi xp ua
  have bq := strip_tape Z hw subΩ idx shift box hy yv hi yq vb
  rcases act.2 _ _ (ten.2 _ _ xy _ hi _ hp _ hq xp yq) with
    ⟨rfl,_⟩ | ⟨k,hk,l,hl,r,hr,s,hs,rp,sq,pt⟩
  · exact ((unary_read Z ap).2 (subΩ _ hi)).elim
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py (subΩ _ hi) hk ha hr ap rp
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py (subΩ _ hi) hl hb hs bq sq
  exact pt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
