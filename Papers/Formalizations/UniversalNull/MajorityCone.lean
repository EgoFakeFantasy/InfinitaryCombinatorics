import Formalizations.UniversalNull.FibreMajority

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
open Forest Insertion
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
    (vp : Qval_d M B R B Ω t P') (gb : Ω b)
variable (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "mem'" => image_member_l ι inj all
variable (ed : M.MemberSubset E D)
    (dense : ∀ x, M.mem x C → ∃ y, Below_d M C S C y x ∧ ∃ Y, M.mem Y E ∧ M.mem y Y)
    (dir : ∀ X, M.mem X E → ∀ Y, M.mem Y E → ∃ L, M.mem L E ∧
      M.MemberSubset X L ∧ M.MemberSubset Y L)

section
variable (M : Structure.{u})
set_predicate CommonBelow_d / commonBelow_m (B R X Y q) in M :=
  ⟪∃ x ∈ X, x ∈ Y ∧ ∃ p ∈ B, entry_sat_l(p,q,R) ∧ ∃ s, kpair_sat_l(x,p,s)⟫
set_predicate Protected_d / protected_m (B R b w D X U y) in M :=
  ⟪∀ q ∈ B, entry_sat_l(q,y,R) → ∀ Y ∈ D, majorityWitness_sat_l(B,R,b,w,Y,U,q) →
    CommonBelow_d(B,R,X,Y,q)⟫
end

include ord step big reg gen va vt gb chk in
theoremₛ dominant_common (rand : Full_d (pairing ez) (ι w) P' A' T')
    (hx : M.mem X D) (sx : hit X s') (hy : M.mem Y D)
    (ex : Expand_d (Ext) (ι w) P' (ι U) u')
    (dom : DominatesBox_d (pairing ez) (ι w) P' u' s')
    (gq : Ω q) (mq : MajorityWitness_d M B R b w Y U q) :
    CommonBelow_d M B R X Y q := by
  obtain_dep ⟨r,ry,maj⟩ := (witness_in_fiber Z ord step reg gen hy ι chk).mp ⟨q,gq,mq⟩
  have hs := fiber_member Z ord step reg gen va gb hx sx
  have hr := fiber_member Z ord step reg gen va gb hy ry
  have both : Cmp_d Ext A' T' A' s' r := by
    apply Classical.byContradiction
    intro apart
    have nz : (Ext).Models ZFC := ez
    obtainₛ I',cut := ⟪z ∈ r | z ∈ s'⟫
    have nul := apart_null ez rand hs hr apart (X := I') (fun z => (cut z).trans and_comm)
    exact maj P' u' rand.2.1.1 ex (dom.2 r ⟨I',cut,nul⟩)
  obtain_dep ⟨v,vs,vr⟩ := both
  obtain_dep ⟨x,p,s,xx,gp,xp,sv⟩ := sx
  obtain_dep ⟨y,a,t,yy,ga,ya,tv⟩ := ry
  have ox := (reg.1 X).mp hx
  have oy := (reg.1 Y).mp hy
  have xc := (ox.1 x xx).1
  have yc := (oy.1 y yy).1
  obtain_dep ⟨d,m,u,dm,gm,_,dx,dy⟩ := two_step_common_l ord zf gen step big va vt xc yc
    xp ya gp ga sv tv vs.1 vs.2.2 vr
  obtain_dep ⟨n,gn,nm,nq⟩ := gen.directed _ _ gm gq
  have ne := gen.proper _ gn
  obtain_dep ⟨j,jn,jd⟩ := two_step_lift_l ord zf step big (qval_name_l vt) dx.1 dm ⟨ne.1,ne.2,nm⟩
  exact ⟨j,ox.2.1 x j xc (below_trans_l big xc jd dx) xx,
    oy.2.1 y j yc (below_trans_l big yc jd dy) yy,n,ne.1,nq,u,jn⟩

include ord step big reg gen va vt gb chk in
theoremₛ dominant_cone (rand : Full_d (pairing ez) (ι w) P' A' T')
    (hx : M.mem X D) (sx : hit X s')
    (ex : Expand_d (Ext) (ι w) P' (ι U) u')
    (dom : DominatesBox_d (pairing ez) (ι w) P' u' s') :
    ∃ y, Ω y ∧ Protected_d M B R b w D X U y := by
  obtainₛ I,cut := ⟪q ∈ B | ∃ Y ∈ D, majorityWitness_sat_l(B,R,b,w,Y,U,q) ∧
    ¬ commonBelow_sat_l(B,R,X,Y,q)⟫
  obtainₛ J,dec := ⟪y ∈ B | y ∈ I ∨ ∀ q ∈ I, ¬ entry_sat_l(q,y,R)⟫
  obtain_dep ⟨y,gy,yj⟩ := gen.meets b gb J (by
    intro p hp
    by_cases bad : ∃ q, M.mem q I ∧ ent q p R
    · obtain_dep ⟨q,hq,qp⟩ := bad
      have qb := ((cut _).mp hq).1
      exact ⟨q,⟨qb,proper Z qb,qp⟩,(dec _).mpr ⟨qb,.inl hq⟩⟩
    exact ⟨p,below_refl_l ord hp.1 hp.2.1,(dec _).mpr ⟨hp.1,.inr (fun q h qp => bad ⟨q,h,qp⟩)⟩⟩)
  rcases ((dec y).mp yj).2 with yes | no
  · obtain_dep ⟨_,Y,hy,mq,fail⟩ := (cut _).mp yes
    exact (fail (dominant_common Z ord step big reg gen va vt gb ι chk rand hx sx hy ex dom gy mq)).elim
  exact ⟨y,gy,fun q hq qy Y hy mq => Classical.byContradiction fun bad =>
    no q ((cut _).mpr ⟨hq,Y,hy,mq,bad⟩) qy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
