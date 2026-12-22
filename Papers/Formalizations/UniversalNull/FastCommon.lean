import Formalizations.UniversalNull.StageRefinement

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen in
theoremₛ overtake_at (hf : M.mem f D) (hit : ∃ p, M.mem p f ∧ Ω p)
    (he : M.mem e D) (hd : M.mem d D) (fd : ent f d S)
    (fast : Fast_d M w f e d R C)
    (ok : ∀ i, M.mem i w → ∃ n, M.mem n w ∧ ∃ t, (M.mem t d ∧ Ω t) ∧ Answer_d M H i n t)
    (hl : M.mem l w) :
    ∃ i, M.mem i w ∧ ¬ M.mem i l ∧ ∃ n, M.mem n w ∧
      (∃ p, (M.mem p d ∧ Ω p) ∧ Answer_d M H i n p) ∧
      ∃ j, M.mem j w ∧ M.mem n j ∧ ∃ q, (M.mem q e ∧ Ω q) ∧ Answer_d M C i j q := by
  have g := prep.sys.local_generic Z hf gen hit
  obtain_dep ⟨x,gx⟩ := g.inhabited
  obtainₛ E,cut := ⟪r ∈ f | failure_sat_l(w,f,d,R,H,r) ∨ overtakes_sat_l(w,e,d,R,C,H,l,r)⟫
  obtain_dep ⟨r,gr,hr⟩ := g.meets x gx E (by
    intro y hy
    obtain_dep ⟨r,hr,ry,out⟩ := fast H l hl y hy.1
    exact ⟨r,⟨hr,(prep.sys.inside f hf r hr).2,ry⟩,(cut r).mpr ⟨hr,out⟩⟩)
  rcases ((cut r).mp hr).2 with ⟨i,hi,miss⟩ | ⟨i,hi,il,j,hj,n,hn,nj,⟨q,hq,rq,ans⟩,p,hp,rp,test⟩
  · obtain_dep ⟨n,hn,t,⟨ht,gt⟩,ans⟩ := ok i hi
    obtain_dep ⟨s,gs,st⟩ := prep.sys.refine_hit Z gen hf hit hd fd ht gt
    obtain_dep ⟨u,gu,ur,us⟩ := g.directed r s gr gs
    have ut := prep.sys.order.trans u s t (gen.proper u gu.2).1 (gen.proper s gs.2).1
      (gen.proper t gt).1 us st
    exact (miss u gu.1 ur n hn ⟨t,ht,ut,ans⟩).elim
  have up q (hq : M.mem q B) (rq : ent r q R) := gen.upward r q gr.2 hq rq
  exact ⟨i,hi,il,n,hn,⟨p,⟨hp,up p (prep.sys.inside d hd p hp).1 rp⟩,test⟩,
    j,hj,nj,q,⟨hq,up q (prep.sys.inside e he q hq).1 rq⟩,ans⟩

include prep gen in
theoremₛ common_stage (hd : M.mem d D) (dHit : ∃ p, M.mem p d ∧ Ω p)
    (he : M.mem e D) (eHit : ∃ p, M.mem p e ∧ Ω p) :
    ∃ f, M.mem f D ∧ ent f d S ∧ ent f e S ∧ ∃ r, M.mem r f ∧ Ω r := by
  obtain_dep ⟨p,hp,gp⟩ := dHit
  obtain_dep ⟨q,hq,gq⟩ := eHit
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨f,hf,hr⟩ := prep.sys.located r (gen.proper r gr).1 (gen.proper r gr).2
  exact ⟨f,hf,prep.sys.drop f d hf hd r p hr hp rp,prep.sys.drop f e hf he r q hr hq rq,r,hr,gr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
