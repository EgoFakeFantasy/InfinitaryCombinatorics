import Formalizations.UniversalNull.KeyDecoding
import Formalizations.UniversalNull.RowTransport
import Formalizations.UniversalNull.BoxMotion
import Formalizations.UniversalNull.KeyTube

/-! The prescribed-key box itself is a row of disjoint cells. Existing finite row transport moves any separated box inside it with a single label. -/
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
variable {F₀ U' G₃ G₄ Γ₃ Γ₄ Ξ Ξ' : M.Domain}
    (cart : prod X w P) (fam : Family_d pairs w P X F₀) (grp : AutGroup_d M X U' F₀)
    (alg : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (rep : LabelAction_d pairs F₀ Y L G₃ Γ)
    (small : fin Ω) (idx : TapeIndex_d M w Ω Ω₀)
variable {W' : M.Domain} (subΩ : M.MemberSubset Ω w) (ne : ∃ i, M.mem i Ω)
    (keys : KeyTapes_d M w Ω Ω₀) (box : KeyCylinder_d M w P Ω Ω₀ U)

include hw py idx subΩ box in
theoremₛ target_row : ∃ Q, CellRow_d pairs w P Ω Q ∧ TrackBox_d M w P Ω₀ Q U := by
  obtain_dep ⟨g,shift⟩ := key_shift Z hw subΩ idx
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtainₛ H',power := ⟪𝒫(P)⟫
  obtainₛ Q,ff,read := ⟪c ∈ Ω ↦ A ∈ H' | Prefix.keyTube_sat_l(w,P,c,o,w,A)⟫ using pairs
  case total => exact fun _ _ => key_tube Z _ _ _ _ _
  case unique =>
    intro c _ X Y cx cy
    exact Z.1.eq_of_same_members X Y (fun t => (cx t).trans (cy t).symm)
  case bound => exact fun _ A _ ca => (power A).mpr (fun _ h => ((ca _).mp h).1)
  have cell c A (ca : ent c A Q) x : M.mem x A ↔
      M.mem x P ∧ ∃ a, M.mem a P ∧ Unary_d pairs w c a x := by
    rw [((read _ _).mp ca).2 x]
    refine ⟨fun ⟨h,a,ha,ax,_⟩ => ⟨h,a,ha,ax⟩,?_⟩
    rintro ⟨h,a,ha,ax⟩
    exact ⟨h,a,ha,ax,fun i hi => (empty i hi).elim⟩
  refine ⟨Q,⟨⟨H',power,ff⟩,?_,?_⟩,?_⟩
  · exact fun c A ca => ⟨c,subΩ _ (ff.input_mem_of_pairMember ca),o,ho,w,
      (py _).mpr (fun _ h => h),((read _ _).mp ca).2⟩
  · intro c d A B x ca db xa xb
    obtain_dep ⟨_,a,ha,ax⟩ := (cell _ _ ca _).mp xa
    obtain_dep ⟨_,b,hb,bx⟩ := (cell _ _ db _).mp xb
    obtain ⟨rfl,_⟩ := unary_decode Z hw py (subΩ _ (ff.input_mem_of_pairMember ca))
      (subΩ _ (ff.input_mem_of_pairMember db)) ha hb ax bx
    exact fun _ => Iff.rfl
  intro x
  constructor
  · intro hx
    have px := ((box _).mp hx).1
    have codes := (box_codes Z hw py subΩ idx shift box px).mp hx
    exact ⟨px,fun c A ca a ha xa => (cell _ _ ca _).mpr
      ⟨ha,codes _ (ff.input_mem_of_pairMember ca) _ ha xa⟩⟩
  rintro ⟨px,tracks⟩
  apply (box_codes Z hw py subΩ idx shift box px).mpr
  intro c hc a ha xa
  obtain_dep ⟨A,_,ca⟩ := ff.2.2 _ hc
  exact ((cell _ _ ca _).mp (tracks _ _ ca _ ha xa)).2


include hw py small idx cart fam in
theoremₛ transport_row (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)
    (one : TrackBox_d M w P Ω₀ Q I) (two : TrackBox_d M w P Ω₀ O U) :
    ∃ σ, M.mem σ F₀ ∧ ∀ τ α, UnaryAction_d pairs w P σ τ → Prefix.Tensor_d pairs w P Ω Ω₀ τ α →
      ∀ x y, M.mem x I → ent x y α → M.mem y U := by
  obtain_dep ⟨n,f,hn,sf⟩ := cell_tiles Z hw small left
  obtain_dep ⟨m,g,hm,dg⟩ := cell_tiles Z hw small right
  obtain_dep ⟨N,hN,nn,mn⟩ := join_nat Z hw hn hm
  have src := grow_row Z sf nn
  have dst := grow_row Z dg mn
  obtain_dep ⟨σ,hs,move,_⟩ := row_transport Z hw py left right hN src dst cart fam
  obtain_dep ⟨l,_,fp⟩ := (fam _).mp hs
  obtain_dep ⟨_,_,ff⟩ := left.1
  obtain_dep ⟨_,_,gg⟩ := right.1
  obtain_dep ⟨_,fu⟩ := src.1
  obtain_dep ⟨_,gv⟩ := dst.1
  let relation c A B := ent c A Q ∧ ent c B O
  refine ⟨σ,hs,fun τ α act ten =>
    (box_forward Z hw py small idx (Φ := relation) ?_ ?_ (I := I) (U := U) ?_ ?_ fp act ten).1⟩
  · intro c hc
    obtain_dep ⟨A,_,ca⟩ := ff.2.2 _ hc
    obtain_dep ⟨B,_,cb⟩ := gg.2.2 _ hc
    exact ⟨A,B,ca,cb⟩
  · rintro c A B ⟨ca,cb⟩
    have hc := ff.input_mem_of_pairMember ca
    obtain_dep ⟨u,_,cu⟩ := fu.2.2 c hc
    obtain_dep ⟨v,_,cv⟩ := gv.2.2 c hc
    obtain_dep ⟨A',ca',k,hk,n,hn,a,_,tu,ta⟩ := src.2 c u cu
    obtain_dep ⟨B',cb',k',hk',m,hm,b,_,tv,tb⟩ := dst.2 c v cv
    obtain rfl := ff.1.2 _ _ _ ca' ca
    obtain rfl := gg.1.2 _ _ _ cb' cb
    have sub := (hw.isOrdinal kp).transitive N hN
    exact ⟨hc,k,sub _ hk,k',sub _ hk',n,sub _ hn,m,sub _ hm,a,b,ta,tb,
      move c u v k n a k' m b cu cv tu tv⟩
  · intro u
    rw [one u]
    refine and_congr Iff.rfl ⟨fun H c A _ ok => H c A ok.1,?_⟩
    intro H c A ca
    obtain_dep ⟨B,_,cb⟩ := gg.2.2 c (ff.input_mem_of_pairMember ca)
    exact H c A B ⟨ca,cb⟩
  intro u
  rw [two u]
  refine and_congr Iff.rfl ⟨fun H c _ B ok => H c B ok.2,?_⟩
  intro H c B cb
  obtain_dep ⟨A,_,ca⟩ := ff.2.2 c (gg.input_mem_of_pairMember cb)
  exact H c A B ⟨ca,cb⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
