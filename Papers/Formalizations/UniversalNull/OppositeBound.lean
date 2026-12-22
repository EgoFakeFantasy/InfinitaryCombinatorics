import Formalizations.UniversalNull.SectionRepresentative
import Formalizations.UniversalNull.BooleanSplit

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

include Z hw in
theoremₛ no_common_part (random : Full_d pairs w P D V) (hs : M.mem s D)
    (sx : Almost_d pairs w P s X) (sy : Almost_d pairs w P s Y)
    (dis : ∀ x, M.mem x X → ¬M.mem x Y) : False := by
  obtain ⟨ms,pos⟩ := (random.1 _).mp hs
  apply pos
  refine ⟨ms.1,?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,eu,xu⟩ := sx _ hj
  obtain_dep ⟨V,ev,yv⟩ := sy _ hj
  obtain_dep ⟨T,err,un⟩ := error_add Z hw random.2.1.1 hj sj.predecessor_mem eu ev
  refine ⟨T,err.1,err.2,?_⟩
  intro x h
  by_cases hx : M.mem x X
  · exact (un x).mpr (.inr (yv _ h (dis x hx)))
  exact (un x).mpr (.inl (xu _ h hx))

include Z hw ord gen va vt gb nat random stage in
theoremₛ hit_from_opposite (hx : M.mem X D) (neg : BooleanZF.Imp_d pairs D V X z Y)
    (upper : ∀ t, hit Y t → Almost_d tar (ι w) P' t Y')
    (dis : ∀ x, (Ext).mem x X' → ¬(Ext).mem x Y')
    (hs : (Ext).mem s' A') (sx : Almost_d tar (ι w) P' s' X') : hit X s' := by
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := stage
  have hc := (reg.1 _).mpr (full_open Z C S)
  have roof E (he : M.mem E D) := (reg.2.2 _ _).mpr
    ⟨he,hc,fun _ h => (((reg.1 _).mp he).1 _ h).1⟩
  obtain ⟨_,join⟩ := Samples.divide_event Z hw alg.toBoolean_d hc hx neg
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs alg.order hx hc (roof _ hx)))
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs alg.order neg.1 hc (roof _ neg.1)))
  obtainₛ U,un := ⟪X ∪ Y⟫
  have dense := join_dense Z big reg hx neg.1 join un
  have oa := random.2.2.1
  apply Prefix.fiber_regular Z ord step big reg gen va vt gb hx hs
  intro t ht ts
  obtain_dep ⟨r,rt,x,p,u,xu,gp,xp,vu⟩ := section_dense Z ord step big gen va vt gb
    ((two_step_fiber_l ord zf gen step gb va t).mp ht) (fun _ h => h) dense
  rcases (un _).mp xu with xx | xy
  · exact ⟨r,⟨x,p,u,xx,gp,xp,vu⟩,r,rt,oa.refl _ rt.1⟩
  have rs := (random.2.1.2.2.2.1 r rt.1 _ hs).mp (oa.trans _ _ _ rt.1 ht hs rt.2.2 ts)
  exact (no_common_part ez nat random rt.1 (almost_trans ez nat random.2.1.1
    (almost_incl ez nat P' rs) sx) (upper _ ⟨x,p,u,xy,gp,xp,vu⟩) dis).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
