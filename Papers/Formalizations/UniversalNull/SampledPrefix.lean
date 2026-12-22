import Formalizations.UniversalNull.SeenProjection
import Formalizations.UniversalNull.InitialSample

/-! Every occurrence of a prefix label lies below the prefix column. The assertion passes to its regular-open closure. -/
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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (nt : Name_d M v T)

    (dense : Dmap_d C K C e J e W) (oe : Cond_order_d M e J e)
    (pre : Forces_d M v L v (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) d)
    (mark : MarkRelation_d M v L d k P s C W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)
local_alias "pulled" => Pull_generic_d M W Δ
local_alias "first" => First_generic_d M v L pulled
local_alias "Base" => extension_l M zf v L v first
local_alias "Stage" => extension_l M zf e J e Δ
local_alias "second" => Second_generic_d M zf v L v first pulled
variable (values : ForestValues Z w s G R b v L d A T t₀ ord)
    (nh : Name_d M v t₀) (hk : M.mem k w)
    (os : Cond_order_d M s R s) (pr : Projection_d pairs s R v L G)
open Support BooleanZF
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)
    (leg : ProjectSection_d pairs e J v L g i)
    (comp : Composite_d M W g f)
    (col : ProjectSection_d pairs s R v L G j)
    (alg : Cba_d pairs Y O z) (part : PositivePart_d M Y O z e J)
variable {Y₃ Z₃ X₃ A₃ T₃ b₃ W₃ C₃ K₃ c₃ f₃ D₃ V₃ F₃ E₃ L₃ Ψ₃ Φ₃ : M.Domain}
    (st : RandomStage_d pairs w P e J C X₃ Y₃ z A₃ T₃ b₃ W₃ C₃ K₃ c₃ f₃ D₃ V₃ F₃ E₃ L₃ Ψ₃ Φ₃)
    (table : BirthTable_d pairs w P s R v L d C W e J C A₃ L₃ C₃ H)

include ord step dst nt dense pre values nh onto coord leg comp col alg part st table in
theoremₛ sampled_prefix_le (qt : ent q t j) (qr : ent q r i)
    (rx : ent r x Φ₃) (hy : M.mem y D₃) (cl : EventClosure_d M C₃ K₃ H t y) : ent y x V₃ := by
  obtain_dep ⟨oe,_,_,_,_,names,_,next,big,_,_,_,_,_,proj,reg,_,_,ev,_,ff,cols,_⟩ := st
  have hx := ff.output_mem_of_pairMember rx
  have ox := (reg.1 _).mp hx
  refine (reg.2.2 _ _).mpr ⟨hy,hx,?_⟩
  intro l ly
  obtain ⟨hl,hit⟩ := (cl _).mp ly
  apply ox.2.2 _ hl (proper Z hl)
  intro m ml
  obtain_dep ⟨n,nm,h,hh,th,nh'⟩ := hit _ ml
  obtain_dep ⟨_,_,p,u,B,b₁,hp,cb,ch,rect,pe,k,hk,a,ha,at',see⟩ := (table _ _).mp th
  obtain_dep ⟨_,_,_,_,t',tb,_⟩ := common_rectangle Z oe names next ev.1 enum onto hh hh
    hp cb ch rect hp cb ch rect ⟨h,below_refl_l big hh (proper Z hh),big.refl _ hh⟩
  obtain_dep ⟨u',hu',_,settled⟩ := see _ tb
  obtain_dep ⟨μ,mark⟩ := mark_relation Z v L d k P s C W e J
  have pr := settled_below_prefix Z ord step dst nt dense oe pre mark values nh enum onto coord leg
    comp col alg part hu' ha pe settled at' qt qr
  have hX := ((cols _ _ rx).2.2 h p ((proj _ _).mpr ⟨hh,u,hp⟩)).1 pr
  exact ⟨n,nm,ox.2.1 h n hh ⟨nm.1,nm.2.1,nh'⟩ hX⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
