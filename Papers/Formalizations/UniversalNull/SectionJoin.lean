import Formalizations.UniversalNull.SectionDensity

/-! Joins are regularized unions, also in the evaluated section. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

include Z big reg in
theoremₛ join_dense (hx : M.mem X D) (hy : M.mem Y D)
    (join : BooleanZF.Join_d pairs D V X Y L)
    (un : ∀ a, M.mem a U ↔ M.mem a X ∨ M.mem a Y) :
    ∀ a, M.mem a L → Dense_d M C S C (fun v => M.mem v U) a := by
  obtain_dep ⟨I,op,cut⟩ := ropen_closure_l zf big U
  have hi := (reg.1 _).mpr op
  have part {Q} (hq : M.mem Q D) (sub : M.MemberSubset Q U) : ent Q I V := by
    refine (reg.2.2 _ _).mpr ⟨hq,hi,?_⟩
    intro x xq
    have oq := (reg.1 _).mp hq
    have xc := oq.1 _ xq
    exact (cut x).mpr ⟨xc.1,xc.2,fun y yx => ⟨y,below_refl_l big yx.1 yx.2.1,
      sub y (oq.2.1 _ _ xc.1 yx xq)⟩⟩
  have li := (join.2 I hi).mpr ⟨part hx (fun _ h => (un _).mpr (.inl h)),
    part hy (fun _ h => (un _).mpr (.inr h))⟩
  exact fun a ha => ((cut _).mp (((reg.2.2 _ _).mp li).2.2 _ ha)).2.2

include ord step big reg alg gen va vt gb ro in
theoremₛ section_join (hx : M.mem X D) (hy : M.mem Y D)
    (cx : ∀ s, (Ext).mem s X' ↔ hit X s) (cy : ∀ s, (Ext).mem s Y' ↔ hit Y s)
    (hx' : (Ext).mem X' K') (hy' : (Ext).mem Y' K') {L' : (Ext).Domain}
    (hl' : (Ext).mem L' K') (cl : ∀ s, (Ext).mem s L' ↔ hit L s)
    (join : BooleanZF.Join_d pairs D V X Y L) : BooleanZF.Join_d tar K' H' X' Y' L' := by
  obtain ⟨xl,yl⟩ := (join.2 L join.1).mp (alg.order.refl L join.1)
  refine ⟨hl',?_⟩
  intro a ha
  constructor
  · intro la
    have sub := ((ro.2.2 _ _).mp la).2.2
    refine ⟨(ro.2.2 _ _).mpr ⟨hx',ha,?_⟩,(ro.2.2 _ _).mpr ⟨hy',ha,?_⟩⟩
    · intro s sx
      obtain ⟨x,p,u,xx,gp,xp,vu⟩ := (cx _).mp sx
      exact sub s ((cl _).mpr ⟨x,p,u,((reg.2.2 _ _).mp xl).2.2 _ xx,gp,xp,vu⟩)
    intro s sy
    obtain ⟨x,p,u,xy,gp,xp,vu⟩ := (cy _).mp sy
    exact sub s ((cl _).mpr ⟨x,p,u,((reg.2.2 _ _).mp yl).2.2 _ xy,gp,xp,vu⟩)
  rintro ⟨xa,ya⟩
  obtainₛ U,un := ⟪X ∪ Y⟫
  have dense := join_dense Z big reg hx hy join un
  refine (ro.2.2 _ _).mpr ⟨hl',ha,?_⟩
  intro s sl
  have ol := (ro.1 _).mp hl'
  obtain ⟨hs,ns⟩ := ol.1 _ sl
  apply ((ro.1 _).mp ha).2.2 s hs ns
  intro t ts
  obtain_dep ⟨v,vt',x,p,u,xu,gp,xp,vu⟩ := section_dense Z ord step big gen va vt gb
    ((cl _).mp (ol.2.1 s t hs ts sl)) (fun _ h => (((reg.1 _).mp join.1).1 _ h).1) dense
  refine ⟨v,vt',?_⟩
  rcases (un _).mp xu with xx | xy
  · exact ((ro.2.2 _ _).mp xa).2.2 _ ((cx _).mpr ⟨x,p,u,xx,gp,xp,vu⟩)
  exact ((ro.2.2 _ _).mp ya).2.2 _ ((cy _).mpr ⟨x,p,u,xy,gp,xp,vu⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
