import Formalizations.UniversalNull.SectionSource
import Formalizations.UniversalNull.OldSections

/-! Extract two independent finite records, one from each source. Any new generic through both records witnesses positive overlap. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
variable {offer left right : M.Domain → M.Domain → M.Domain → Prop}
    (one : SectionQuotes Z ord gen ι w P x A' P' left)
    (two : SectionQuotes Z ord gen ι w P y A' P' right)

include Z hw in
theoremₛ overlap_positive (random : Full_d pairs w P D V)
    (hs : M.mem s D) (sx : Almost_d pairs w P s X) (sy : Almost_d pairs w P s Y)
    (cut : ∀ x, M.mem x H ↔ M.mem x X ∧ M.mem x Y) : ¬ Null_d pairs w P H := by
  intro nul
  have py := random.2.1.1
  have sh := Compression.almost_both Z hw py sx sy (fun x hx hy => (cut _).mpr ⟨hx,hy⟩)
  obtainₛ L,empty := ⟪∅[M]⟫
  have hl : Almost_d pairs w P H L := by
    intro i hi
    obtain_dep ⟨W,op,sm,sub⟩ := nul.2 i hi
    exact ⟨W,⟨op,sm⟩,fun x h _ => sub x h⟩
  exact no_common_part Z hw random hs sx (almost_trans Z hw py sh hl) (fun x _ => empty x)

include hw py inj all nat random one two in
theoremₛ overlap_quotes (sx : hit x s') (sy : hit y s') :
    ∃ n U W u v, M.mem n w ∧ Clopen_d M w P U ∧ Clopen_d M w P W ∧
      Ω u ∧ Ω v ∧ left n U u ∧ right n W v ∧ OverlapGap_d pairs w P n U W := by
  obtain_dep ⟨X,⟨mx,rep⟩,read⟩ := one.1
  obtain_dep ⟨Y,⟨my,rep'⟩,read'⟩ := two.1
  obtain ⟨sa,ax⟩ := (rep _).mp sx
  have ay := ((rep' _).mp sy).2
  have nz := preserves_zfc_l ord Z gen
  obtainₛ L,cut := ⟪a ∈ X | a ∈ Y⟫
  have pos := overlap_positive ez nat random sa ax ay cut
  obtain_dep ⟨m,hm,gap⟩ := gap_for_intersection ez nat random.2.1.1 cut
    (fun _ h => mx.1 _ ((cut _).mp h).1) pos
  obtain ⟨n,hn,rfl⟩ := (all _ _).mp hm
  obtain_dep ⟨U,u,cu,gu,left₁,U',au,tu⟩ := read n hn
  obtain_dep ⟨W,v,cw,gv,right₁,W',aw,tw⟩ := read' n hn
  exact ⟨n,U,W,u,v,hn,cu,cw,gu,gv,left₁,right₁,
    (overlap_trace Z hw py ez ι inj all nat hn cu tu tw (P' := P')).mp (gap _ _ au aw)⟩

include hw py inj all nat random one two in
theoremₛ realize_overlap (hn : M.mem n w) (cu : Clopen_d M w P U) (cw : Clopen_d M w P W)
    (gu : Ω u) (gv : Ω v) (a : left n U u) (b : right n W v)
    (gap : OverlapGap_d pairs w P n U W) :
    ∃ s, hit x s ∧ hit y s := by
  obtain_dep ⟨X,⟨mx,rep⟩,U',au,tu⟩ := one.2 _ _ _ hn cu gu a
  obtain_dep ⟨Y,⟨my,rep'⟩,W',aw,tw⟩ := two.2 _ _ _ hn cw gv b
  have ez' := preserves_zfc_l ord Z gen
  obtainₛ L,cut := ⟪a ∈ X | a ∈ Y⟫
  have py' := random.2.1.1
  have nextGap := (overlap_trace Z hw py ez ι inj all nat hn cu tu tw (P' := P')).mpr gap
  have pos := overlap_of_gap ez nat py' ((mem').mpr hn) au aw nextGap cut
  have ha := (random.1 _).mpr ⟨measurable_inter ez nat py' mx my cut,pos⟩
  exact ⟨L,(rep _).mpr ⟨ha,almost_incl ez nat P' (fun _ h => ((cut _).mp h).1)⟩,
    (rep' _).mpr ⟨ha,almost_incl ez nat P' (fun _ h => ((cut _).mp h).2)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
