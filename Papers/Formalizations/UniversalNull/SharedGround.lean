import Formalizations.UniversalNull.SourceQuotes

/-! A finite pair of clopen approximations certifies overlap throughout a whole rectangle in the first forcing. -/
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
variable {left right : M.Domain → M.Domain → M.Domain → Prop}
    (ql : FromQuotes Z ord w P b t A T x Δ left)
    (qr : FromQuotes Z ord w P b t A T y Θ right)

include hw py stage onto ql qr in
theoremₛ pin_overlap (hx : M.mem x D) (hy : M.mem y D)
    (m : BooleanZF.Meet_d pairs D V x y d) (ad : M.mem a d) (ar : ent a r f) :
    ∃ n U W u v l, M.mem n w ∧ Clopen_d M w P U ∧ Clopen_d M w P W ∧
      left n U u ∧ right n W v ∧ OverlapGap_d pairs w P n U W ∧
      M.mem l B ∧ ent l r R ∧ ent l u R ∧ ent l v R := by
  obtain_dep ⟨_,hb,top,_,_,names,_,step,big,_,_,_,_,pr,coord,reg,alg,_⟩ := stage
  obtain_dep ⟨ac,s,as'⟩ := (coord _ _).mp ar
  have hp := pr.1.output_mem_of_pairMember ar
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := gs.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have nat := (checked_law Z (preserves_zfc_l ord Z gs) e inj full hw py).1
  have rand := Prefix.read_full_random Z ord gs e hw py names inj full hb gb va vt vp
  have one := ql.2 Ω gs gb e chk inj full A' T' P' va vt vp
  have two := qr.2 Ω gs gb e chk inj full A' T' P' va vt vp
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step as').mp ac).1,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  obtain ⟨sx,sy⟩ := (section_inter Z ord step big reg alg gs va vt gb rand.2.2.1 hx hy m s').mp
    ⟨a,r,s,ad,gp,as',vs⟩
  obtain_dep ⟨n,U,W,u,v,hn,cu,cw,gu,gv,lq,rq,gap⟩ :=
    overlap_quotes Z hw py ord gs e inj full nat rand one two sx sy
  obtain_dep ⟨j,gj,ju,jv⟩ := gs.directed _ _ gu gv
  obtain_dep ⟨l,gl,lr,lj⟩ := gs.directed _ _ gp gj
  have hl := (gs.proper _ gl).1
  have hj := (gs.proper _ gj).1
  exact ⟨n,U,W,u,v,l,hn,cu,cw,lq,rq,gap,hl,lr,
    ord.trans _ _ _ hl hj (gs.proper _ gu).1 lj ju,ord.trans _ _ _ hl hj (gs.proper _ gv).1 lj jv⟩

include hw py stage onto ql qr in
theoremₛ below_overlap (hx : M.mem x D) (hy : M.mem y D)
    (m : BooleanZF.Meet_d pairs D V x y d)
    (hn : M.mem n w) (cu : Clopen_d M w P U) (cw : Clopen_d M w P W₁)
    (lq : left n U u) (rq : right n W₁ v) (gap : OverlapGap_d pairs w P n U W₁)
    (hu : M.mem u B) (hv : M.mem v B)
    (hp : M.mem p B) (pu : ent p u R) (pv : ent p v R) :
    ∃ a, M.mem a d ∧ ∃ l, ent a l f ∧ ent l p R := by
  obtain_dep ⟨_,hb,top,_,_,names,_,step,big,_,_,_,_,pr,coord,reg,alg,_⟩ := stage
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := gs.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have nat := (checked_law Z (preserves_zfc_l ord Z gs) e inj full hw py).1
  have rand := Prefix.read_full_random Z ord gs e hw py names inj full hb gb va vt vp
  have one := ql.2 Ω gs gb e chk inj full A' T' P' va vt vp
  have two := qr.2 Ω gs gb e chk inj full A' T' P' va vt vp
  obtain_dep ⟨s',sx,sy⟩ := realize_overlap Z hw py ord gs e inj full nat rand one two hn cu cw
    (gs.upward _ _ gp hu pu) (gs.upward _ _ gp hv pv) lq rq gap
  obtain_dep ⟨a,r,s,ad,gr,key,_⟩ :=
    (section_inter Z ord step big reg alg gs va vt gb rand.2.2.1 hx hy m s').mpr ⟨sx,sy⟩
  have op := (reg.1 _).mp m.1
  have ac := (op.1 _ ad).1
  obtain_dep ⟨l,gl,lr,lp⟩ := gs.directed _ _ gr gp
  obtain_dep ⟨a',a'l,aa⟩ := two_step_lift_l ord zf step big names.2.1 ac key
    (r := l) ⟨(gs.proper _ gl).1,(gs.proper _ gl).2,lr⟩
  exact ⟨a',op.2.1 _ _ ac aa ad,l,(coord _ _).mpr ⟨aa.1,s,a'l⟩,lp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
