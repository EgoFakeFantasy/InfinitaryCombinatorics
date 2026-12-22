import Formalizations.UniversalNull.ChangeSeed
import Formalizations.UniversalNull.ChangeOpen
import Formalizations.UniversalNull.JoinedBound

/-! Reflect open bounds on the substituted section to the original section inside the chart range. Only a positive refinement is needed inside each clopen test. -/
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
variable {χ : M.Domain} (change : InputChange_d pairs P D V z Φ Ψ g r χ)

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random change in
theoremₛ change_bound (hr : M.mem r D) (xx : ent X x χ)
    (op : Open_d (Ext) (ι w) P' O') (mov : Meas_d tar (ι w) P' V')
    (covers : CoversImages ι w P g P' O' V')
    (small : ∀ t, hit x t → Almost_d tar (ι w) P' t O')
    (sx : hit X s') (sr : hit r s') : Almost_d tar (ι w) P' s' V' := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,_,_,_,cm,_⟩ := st
  have hx := change.1.function.input_mem_of_pairMember xx
  have sa := Prefix.fiber_member Z ord step reg gen va gb hr sr
  obtain_dep ⟨L',ro,rep⟩ := event_of_meas ez nat random mov
  apply ((rep _).mp (ro.2.2 _ sa (proper ez sa) ?_)).2
  intro t ts
  have oa := random.2.2.1
  have tx := hit_lower Z ord step big reg gen va vt gb oa hx sx ts
  have tr := hit_lower Z ord step big reg gen va vt gb oa hr sr ts
  obtain_dep ⟨u,hu,forward,back⟩ := change_seed Z ord gen va vt gb oa stage change hr tr
  obtain_dep ⟨v,hv,vu,U',cu,uo,vc⟩ := clopen_part_of_open ez nat random hu op
    (small _ (forward _ _ xx tx))
  obtain_dep ⟨U,cl,pos,exp⟩ := trace_cell Z hw py ord gen ι inj all nat random hv cu vc
  obtain_dep ⟨Y,Y',cy,pre,ey,yv⟩ := covers _ _ cl exp uo
  have posY : ∃ a, M.mem a Y := by
    obtain_dep ⟨a,ha⟩ := pos
    obtain_dep ⟨_,y,hy,_⟩ := (pre _).mp ha
    exact ⟨y,hy⟩
  obtain_dep ⟨i,_,ui⟩ := cm.1 _ cl
  obtain_dep ⟨j,_,yj⟩ := cm.1 _ cy
  have vi := (clopen_hits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random ui
    pos exp v).mpr ⟨hv,almost_incl ez nat P' vc⟩
  obtain_dep ⟨d,dt,dj⟩ := back j i (change.2.2.1 _ _ _ _ pre yj ui)
    v ⟨hv,proper ez hv,vu⟩ vi
  have dy := ((clopen_hits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random
    yj posY ey d).mp dj).2
  exact ⟨d,dt,(rep _).mpr ⟨dt.1,almost_trans ez nat random.2.1.1 dy (almost_incl ez nat P' yv)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
