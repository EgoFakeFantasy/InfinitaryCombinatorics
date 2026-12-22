import Formalizations.UniversalNull.PackPositive
import Formalizations.UniversalNull.StageNormal

/-! The value of a packed clopen is the internal supremum of the corresponding two-stage rectangles. -/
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
variable (part : PositivePart_d M D V z I J)
    {Γ₀ : (Ext).Domain → Prop} (gg : Generic_d Ext A' T' A' Γ₀)
local_alias "atB" => extension_l M zf B R B
local_alias "chosen" => InputFilter Z B R D Ω Γ₀
local_alias "nextExt" => extension_l M zf I J I chosen
local_alias "nextOrd" => part_order Z alg (fun _ h => h) part
variable {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    (names : FactorNames_d M B R A T t)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (e : M.Domain → N₂.Domain)
variable {α₀ β₀ ξ₀ : M.Domain → Prop}
local_alias "valB" => Qval_d M B R B
local_alias "atI" => extension_l M zf I J I
variable {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
variable (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (part₂ : PositivePart_d M D₂ V₂ z₂ I₂ J₂)
    (split : BitSplit_d pairs w h l)
variable (values : FactorValue Z B R b A T t Ω ι A' T' P')
    (gx : Generic_d M I J I ξ₀) (gb₂ : ξ₀ b₂)
local_alias "mid" => atI ξ₀
variable (θ : (Ext).Domain → (mid).Domain)
    (ti : Function.Injective θ) (ta : ∀ a y, (mid).mem y (θ a) ↔ ∃ x, (Ext).mem x a ∧ θ x = y)
    {x₂ Q₂ L₂ P₂ : (mid).Domain} (sx : (mid).MemberSubset x₂ (θ (ι w)))
    (horizontal : ReadsStage M (mid) (θ ∘ ι) w Φ Ψ Ω ξ₀ x₂)
    (track : Follows θ (ι w) Γ₀ x₂)
    (vert : FactorValue Z I J b₂ A₂ T₂ t₂ ξ₀ (θ ∘ ι) Q₂ L₂ P₂)
    {Γ₁ : (mid).Domain → Prop} (gy : Generic_d (mid) Q₂ L₂ Q₂ Γ₁)
local_alias "endPt" => InputFilter Z I J D₂ ξ₀ Γ₁
local_alias "lastExt" => extension_l M zf I₂ J₂ I₂ endPt
local_alias "paired" => PairedInputs M w P h l Φ Ψ Φ₂ Ψ₂ I J
open Birth
variable {Φ₀ Ψ₀ : M.Domain}
local_alias "alg₂" => BooleanZF.Cba_d pairs D₂ V₂ z₂

section
variable (Λ' : kpair_convention_l.Interpretation M)
set_predicate SplitPiece_d / splitPiece_m (w P h l Ψ Φ₂ Ψ₂ D₂ V₂ U m) in M using Λ' :=
  ⟪∃ A X p q s, rectBelow_sat_l(w,P,h,l,U,A,X) ∧ entry_sat_l(A,p,Ψ) ∧
    entry_sat_l(p,s,Φ₂) ∧ entry_sat_l(X,q,Ψ₂) ∧ BooleanZF.meet_sat_d(D₂,V₂,s,q,m)⟫

set_predicate SplitTable_d / splitTable_m (w P h l Ψ Φ₂ Ψ₂ D₂ V₂ T) in M using Λ' :=
  ⟪∀ U i, entry_sat_l(U,i,T) ↔ CantorMass.clopen_sat_l(w,P,U) ∧
    ∃ L, (∀ m, m ∈ L ↔ SplitPiece_d(w,P,h,l,Ψ,Φ₂,Ψ₂,D₂,V₂,U,m)) ∧
      BooleanZF.bsup_sat_l(D₂,V₂,L,i)⟫
end

local_alias "piece" => SplitPiece_d pairs w P h l Ψ Φ₂ Ψ₂ D₂ V₂
local_alias "table" => SplitTable_d pairs w P h l Ψ Φ₂ Ψ₂ D₂ V₂

theoremₛ split_table (w P h l Ψ Φ₂ Ψ₂ D₂ V₂ : M.Domain) :
    ∃ T, SplitTable_d pairs w P h l Ψ Φ₂ Ψ₂ D₂ V₂ T := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ W,un := ⟪Q ∪ D₂⟫
  obtainₛ T,gr,read := ⟪U,i ∈ W | CantorMass.clopen_sat_l(w,P,U) ∧
    ∃ L, (∀ m, m ∈ L ↔ splitPiece_sat_l(w,P,h,l,Ψ,Φ₂,Ψ₂,D₂,V₂,U,m)) ∧
      BooleanZF.bsup_sat_l(D₂,V₂,L,i)⟫ using pairs
  refine ⟨T,fun U i => (read U i).trans ⟨fun a => a.2.2,?_⟩⟩
  rintro a
  obtain_dep ⟨cl,L,cut,sup⟩ := a
  exact ⟨(un _).mpr (.inl ((pq _).mpr cl.1)),(un _).mpr (.inr sup.1),cl,L,cut,sup⟩

variable (tab : table Ψ₀)
include tab

theoremₛ table_total (ba : alg₂) (cu : Clopen_d M w P U) :
    ∃ i, M.mem i D₂ ∧ ent U i Ψ₀ := by
  obtainₛ L,cut := ⟪m ∈ D₂ | splitPiece_sat_l(w,P,h,l,Ψ,Φ₂,Ψ₂,D₂,V₂,U,m)⟫ using pairs
  obtain_dep ⟨i,sup⟩ := ba.sup L (fun m e => ((cut _).mp e).1)
  refine ⟨i,sup.1,(tab U i).mpr ⟨cu,L,fun m => (cut m).trans ⟨And.right,?_⟩,sup⟩⟩
  rintro a
  refine ⟨?_,a⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,meet⟩ := a
  exact meet.1

include stage₂ part₂ in
theoremₛ paired_table (gb : Generic_d M I₂ J₂ I₂ β₀) (pair : paired α₀ β₀)
    (ui : ent U i Ψ) (uj : ent U j Ψ₀) : α₀ i ↔ β₀ j := by
  obtain_dep ⟨_,ξ,gx,cols,read⟩ := pair
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,ff,_⟩ := stage₂
  obtain_dep ⟨_,L,cut,sup⟩ := (tab _ _).mp uj
  have sub : M.MemberSubset L D₂ := by
    intro m hm
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,meet⟩ := (cut _).mp hm
    exact meet.1
  rw [read _ _ ui,hit_join Z ba part₂ gb sub sup]
  constructor
  · rintro ⟨A,X,rect,⟨p,ap,gp⟩,q,xq,gq⟩
    obtain_dep ⟨s,hs,ps⟩ := ff.2.2 _ (gx.proper p gp).1
    have hq := (map.2 _ _ xq).2.1
    obtain_dep ⟨m,meet⟩ := ba.meet s q hs hq
    exact ⟨m,(hit_meet Z ba part₂ gb hs hq meet).mpr ⟨(cols _ _ ps).mpr gp,gq⟩,
      (cut _).mpr ⟨A,X,p,q,s,rect,ap,ps,xq,meet⟩⟩
  rintro ⟨m,gm,hm⟩
  obtain_dep ⟨A,X,p,q,s,rect,ap,ps,xq,meet⟩ := (cut _).mp hm
  obtain ⟨gs,gq⟩ := (hit_meet Z ba part₂ gb (ff.output_mem_of_pairMember ps)
    (map.2 _ _ xq).2.1 meet).mp gm
  exact ⟨A,X,rect,⟨p,ap,(cols _ _ ps).mp gs⟩,q,xq,gq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
