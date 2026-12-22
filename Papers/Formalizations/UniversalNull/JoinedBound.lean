import Formalizations.UniversalNull.OpenColumns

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
    (hom : BooleanZF.Cbh_d pairs K₀ E₀ o D V z h)
    (sub : M.MemberSubset I K₀) (sup : BooleanZF.Bsup_d pairs K₀ E₀ I Y)
    (yy : ent Y y h)
variable {B₀ : M.Domain} (rows : OpenTiles_d pairs w P B₀ K₀ E₀ Φ₁ Ψ₁ L I)
    (cell : ∀ U j j', ent U j Ψ₁ → ent j j' h → ent U j' Ψ)
    {Ξ₀ : M.Domain → Prop} (seen : ∀ p i i', ent p i Φ₁ → ent i i' h →
      ∀ s, hit i' s ↔ (Ext).mem s A' ∧ Ξ₀ p)

include Z stage gen va vt gb nat random hom sub sup yy in
theoremₛ joined_bound (mo : Meas_d tar (ι w) P' O')
    (upper : ∀ d u, M.mem d I → ent d u h → ∀ s, hit u s → Almost_d tar (ι w) P' s O')
    (hs : hit y s') : Almost_d tar (ι w) P' s' O' := by
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,_,_⟩ := stage
  obtainₛ J,cut := ⟪u ∈ D | ∃ d ∈ I, entry_sat_l(d,u,h)⟫
  have jsub : M.MemberSubset J D := fun _ h => ((cut _).mp h).1
  obtain ⟨up,lo⟩ := hom.sup _ _ _ sub sup yy
  have hy := hom.function.output_mem_of_pairMember yy
  have sy : BooleanZF.Bsup_d pairs D V J y := by
    refine ⟨hy,?_,?_⟩
    · intro u hu
      obtain_dep ⟨_,d,di,du⟩ := (cut _).mp hu
      exact up d u di du
    intro v hv ub
    exact lo _ hv (fun d u di du => ub _ ((cut _).mpr ⟨hom.function.output_mem_of_pairMember du,d,di,du⟩))
  obtain_dep ⟨Z',op,rep⟩ := event_of_meas ez nat random mo
  have sa := Prefix.fiber_member Z ord step reg gen va gb hy hs
  apply ((rep _).mp (op.2.2 _ sa (proper ez sa) ?_)).2
  intro t ts
  obtain_dep ⟨r,rt,u,uj,ur⟩ := section_sup Z ord step big reg gen va vt gb jsub sy
    (hit_lower Z ord step big reg gen va vt gb random.2.2.1 hy hs ts)
  obtain_dep ⟨_,d,di,du⟩ := (cut _).mp uj
  exact ⟨r,rt,(rep r).mpr ⟨rt.1,upper _ _ di du _ ur⟩⟩

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random hom sup yy rows cell seen in
theoremₛ lifted_open_tiles (fc : fn Φ₁ B₀ K₀) (clp : ∀ U j, ent U j Ψ₁ → M.mem j K₀)
    (mo : Meas_d tar (ι w) P' O')
    (le : ∀ p U, Ξ₀ p → ent p U L → Clopen_d M w P U → ∀ u', ex U u' → (Ext).MemberSubset u' O')
    (hs : hit y s') : Almost_d tar (ι w) P' s' O' := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := st
  apply joined_bound Z ord gen va vt gb stage ι nat random hom
    (fun d hd => ((rows d).mp hd).1) sup yy mo ?_ hs
  intro d u di du s su
  obtain_dep ⟨_,p,hp,U,i,j,cl,pos,pu,pi,uj,m⟩ := (rows _).mp di
  obtain_dep ⟨i',hi,ii⟩ := hom.function.2.2 _ (fc.output_mem_of_pairMember pi)
  obtain_dep ⟨j',hj,jj⟩ := hom.function.2.2 _ (clp _ _ uj)
  have cut := hom.meet _ _ _ _ _ _ ii jj du m
  obtain ⟨si,sj⟩ := (section_inter Z ord step big reg alg gen va vt gb random.2.2.1 hi hj cut s).mp su
  have gp := ((seen _ _ _ pi ii s).mp si).2
  obtain_dep ⟨u',exp⟩ := expand ez (ι w) P' (ι U)
  have small := ((clopen_hits Z hw py ord gen va vt gb stage vp ι chk inj all enum onto
    nat random (cell _ _ _ uj jj) pos exp s).mp sj).2
  exact almost_trans ez nat random.2.1.1 small (almost_incl ez nat P' (le _ _ gp pu cl u' exp))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
