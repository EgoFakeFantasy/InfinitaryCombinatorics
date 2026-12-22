import Formalizations.UniversalNull.DirectedPrices
import Formalizations.UniversalNull.SectionMap
import Formalizations.UniversalNull.SectionSup
import Formalizations.UniversalNull.ExhaustiveContinuity

/-! A directed family of old events gives a set of sections in the extension, with the correct regular-open supremum. -/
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
open BooleanZF
open Samples Samples.Average Samples.Mesh Birth
variable (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : Cba_d tar K' H' z') (data : CellPrice_d tar (ι w) P' A' K' H' z' g')
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
local_alias "en" => Entry_d (Ext)

include step big reg gen va vt gb oa ro chk inj all read in
theoremₛ directed_sections (sub : M.MemberSubset I D) (dir : Rising_d M I V)
    (sup : Bsup_d pairs D V I x) (sx : ∀ s, (Ext).mem s X' ↔ hit x s) :
    ∃ J, (Ext).MemberSubset J K' ∧ Rising_d (Ext) J H' ∧ Bsup_d tar K' H' J X' ∧
      ∀ y, (Ext).mem y J ↔ ∃ d, M.mem d I ∧ ∀ s, (Ext).mem s y ↔ hit d s := by
  obtain_dep ⟨U,fu,fib⟩ := section_map Z ord step big reg gen va vt gb oa ro ι inj all read chk
  have nz := preserves_zfc_l ord Z gen
  have az := ZFC.models_zf_l nz
  let L := ι I
  obtainₛ J,cut := ⟪y ∈ K' | ∃ d ∈ L, entry_sat_l(d,y,U)⟫
  have image y : (Ext).mem y J ↔ ∃ d, M.mem d I ∧ en (ι d) y U := by
    constructor
    · intro hy
      obtain ⟨_,a,ha,ay⟩ := (cut _).mp hy
      obtain ⟨d,hd,rfl⟩ := (all I _).mp ha
      exact ⟨d,hd,ay⟩
    rintro ⟨d,hd,dy⟩
    exact (cut _).mpr ⟨fu.output_mem_of_pairMember dy,ι d,(mem').mpr hd,dy⟩
  have mono d e y v (dy : en (ι d) y U) (ev : en (ι e) v U) (de : ent d e V) : en y v H' := by
    obtain ⟨hd,he,lt⟩ := (reg.2.2 _ _).mp de
    refine (ro.2.2 _ _).mpr ⟨fu.output_mem_of_pairMember dy,fu.output_mem_of_pairMember ev,?_⟩
    intro s sy
    obtain ⟨a,p,t,ad,gp,ap,ts⟩ := ((fib d hd _).mp dy s).mp sy
    exact ((fib e he _).mp ev s).mpr ⟨a,p,t,lt _ ad,gp,ap,ts⟩
  have xx := (fib x sup.1 _).mpr sx
  have hx := fu.output_mem_of_pairMember xx
  refine ⟨J,fun _ h => ((cut _).mp h).1,?_,⟨hx,?_,?_⟩,?_⟩
  · intro y hy v hv
    obtain ⟨d,hd,dy⟩ := (image _).mp hy
    obtain ⟨e,he,ev⟩ := (image _).mp hv
    obtain ⟨a,ha,da,ea⟩ := dir _ hd _ he
    obtain ⟨u,_,au⟩ := fu.2.2 _ ((mem').mpr (sub _ ha))
    exact ⟨u,(image _).mpr ⟨a,ha,au⟩,mono _ _ _ _ dy au da,mono _ _ _ _ ev au ea⟩
  · intro y hy
    obtain ⟨d,hd,dy⟩ := (image _).mp hy
    exact mono _ _ _ _ dy xx (sup.2.1 _ hd)
  · intro y hy high
    refine (ro.2.2 _ _).mpr ⟨hx,hy,?_⟩
    intro s hs
    have op := (ro.1 _).mp hx
    have sa := op.1 _ hs
    apply ((ro.1 _).mp hy).2.2 _ sa.1 sa.2
    intro v vs
    obtain ⟨u,uv,d,hd,du⟩ := section_sup Z ord step big reg gen va vt gb sub sup
      ((sx _).mp (op.2.1 _ _ sa.1 vs hs))
    obtain ⟨t,_,dt⟩ := fu.2.2 _ ((mem').mpr (sub _ hd))
    have ty := high t ((image _).mpr ⟨d,hd,dt⟩)
    exact ⟨u,uv,((ro.2.2 _ _).mp ty).2.2 _ (((fib _ (sub _ hd) _).mp dt _).mpr du)⟩
  intro y
  rw [image]
  exact exists_congr fun d => and_congr_right fun hd => fib d (sub _ hd) y

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
