import Formalizations.UniversalNull.MajorityCone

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

include Z enum onto hw py ord names step big reg in
/-- The cylinder and the old condition are chosen before the row. -/
theoremₛ protect_tube (hx : M.mem X D) (nz : X ≠ z) :
    ∃ y n a U, M.mem y B ∧ M.mem n w ∧ Tube_d M P n a U ∧
      Protected_d M B R b w D X U y := by
  obtain_dep ⟨x,xx⟩ := nonempty_open Z reg nz
  have xc := (((reg.1 _).mp hx).1 _ xx).1
  obtain_dep ⟨p,s,xp,_⟩ := (step.conditions _).mp xc
  obtain_dep ⟨sw,hp,_⟩ := (two_step_mem_l step xp).mp xc
  obtain_dep ⟨Ω,g,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := g.upward p b gp step.base hp.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have cond := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,p,s,xc,gp,xp,vs⟩
  have rand := read_full_random Z ord g e hw py names inj all hp.1 gp va vt vp
  have nat := (checked_law Z ez e inj all hw py).1
  have py' := rand.2.1.1
  obtain ⟨meas,pos⟩ := (rand.1 _).mp cond
  obtain_dep ⟨d,_,hd⟩ := nat.1.1
  obtain_dep ⟨n',hn',_,a',_,an,dom⟩ := dominant_tube ez nat py' meas pos hd
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  obtainₛ D',pd := ⟪𝒫(n)⟫
  have same := RandomCode.finite_power Z ez e inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ pd
  obtain_dep ⟨a,_,rfl⟩ := (all D' a').mp ((same a').mpr an)
  obtain_dep ⟨I,cyl⟩ := tube Z P n a
  obtain_dep ⟨I',cyl'⟩ := tube ez P' (e n) (e a)
  have ex := expand_tube Z hw py ez e inj all py' hn cyl cyl'
  obtain_dep ⟨y,gy,shield⟩ := dominant_cone Z ord step big reg g va vt gb e check
    rand hx ⟨x,p,s,xx,gp,xp,vs⟩ ex (dom _ cyl')
  exact ⟨y,n,a,I,(g.proper y gy).1,hn,cyl,shield⟩

include Z enum onto hw py ord top names step big reg ed dense dir in
theoremₛ majority_below (hn : M.mem n w) (cyl : Tube_d M P n a U) (hp : M.mem p B) :
    ∃ Y, M.mem Y E ∧ ∃ q, M.mem q B ∧ ent q p R ∧ MajorityWitness_d M B R b w Y U q := by
  obtain_dep ⟨Ω,g,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := g.upward p b gp step.base (top p hp)
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨Y,hy,r,gr,yr⟩ := fibre_majority Z hw py ord names step big reg g va vt vp gb e
    check inj all ed dense dir hn cyl
  obtain_dep ⟨q,gq,qp,qr⟩ := g.directed _ _ gp gr
  have hq := (g.proper q gq).1
  exact ⟨Y,hy,q,hq,qp,witness_down ord (g.proper _ gr).1 hq qr yr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
