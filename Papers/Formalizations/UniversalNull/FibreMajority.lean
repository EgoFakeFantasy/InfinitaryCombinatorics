import Formalizations.UniversalNull.DirectedMajority
import Formalizations.UniversalNull.MajoritySide
import Formalizations.UniversalNull.SectionDensity
import Formalizations.UniversalNull.SectionMap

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

include ord step reg gen va gb chk inj all ed in
theoremₛ aggregate_sections :
    ∃ J, ∀ s', (Ext).mem s' J ↔ ∃ Y, M.mem Y E ∧ hit Y s' := by
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf step.base
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
  have read := gname_value_l zf ord gen ng vg ι chk
  obtain_dep ⟨X,L,_,graph⟩ := evaluated_graph Z ord gen step gb ι inj all read va chk
  have nz : (Ext).Models ZFC := ez
  let F := ι E
  obtainₛ J,cut := ⟪s ∈ A' | ∃ Y ∈ F, ∃ x ∈ Y, entry_sat_l(x,s,L)⟫
  refine ⟨J,fun s' => (cut s').trans ?_⟩
  constructor
  · rintro ⟨_,Y',hy,x,hx,xs⟩
    obtain_dep ⟨Y,ye,rfl⟩ := (all E Y').mp hy
    obtain_dep ⟨c,p,s,_,gp,cp,rfl,v⟩ := (graph _ _).mp xs
    exact ⟨Y,ye,c,p,s,(mem').mp hx,gp,cp,v⟩
  rintro ⟨Y,ye,c,p,s,cy,gp,cp,v⟩
  have hc := (((reg.1 _).mp (ed Y ye)).1 _ cy).1
  exact ⟨(two_step_fiber_l ord zf gen step gb va s').mpr ⟨c,p,s,hc,gp,cp,v⟩,ι Y,
    (mem').mpr ye,ι c,(mem').mpr cy,(graph _ _).mpr ⟨c,p,s,hc,gp,cp,rfl,v⟩⟩

include hw py ord names step big reg gen va vt vp gb chk inj all ed dense dir in
theoremₛ fibre_majority (hn : M.mem n w) (cyl : Tube_d M P n a U) :
    ∃ Y, M.mem Y E ∧ ∃ p, Ω p ∧ MajorityWitness_d M B R b w Y U p := by
  have rand := read_full_random Z ord gen ι hw py names inj all step.base gb va vt vp
  have nat := (checked_law Z ez ι inj all hw py).1
  obtain_dep ⟨J,cut⟩ := aggregate_sections Z ord step reg gen va gb ι chk inj all ed
  obtainₛ L,un := ⟪⋃E⟫
  have sub : (Ext).MemberSubset J A' := by
    intro s hs
    obtain_dep ⟨Y,hy,sy⟩ := (cut s).mp hs
    exact fiber_member Z ord step reg gen va gb (ed _ hy) sy
  have pred s (hs : (Ext).mem s A') : ∃ t, (Ext).mem t J ∧ Cmp_d Ext A' T' A' s t := by
    have sc : hit C s := (two_step_fiber_l ord zf gen step gb va s).mp hs
    obtain_dep ⟨v,vs,x,p,u,xl,gp,xp,vu⟩ := section_dense Z ord step big gen va vt gb sc
      (fun _ h => h) (U := L) (by
        intro x _ y yx
        obtain_dep ⟨d,dy,h⟩ := dense _ yx.1
        exact ⟨d,dy,(un _).mpr h⟩)
    obtain_dep ⟨Y,hy,xy⟩ := (un x).mp xl
    exact ⟨v,(cut _).mpr ⟨Y,hy,x,p,u,xy,gp,xp,vu⟩,v,vs,rand.2.2.1.refl _ vs.1⟩
  have join s (hs : (Ext).mem s J) t (ht : (Ext).mem t J) :
      ∃ r, (Ext).mem r J ∧ (Ext).MemberSubset s r ∧ (Ext).MemberSubset t r := by
    obtain_dep ⟨X,hx,x,p,u,xx,gp,xp,vu⟩ := (cut s).mp hs
    obtain_dep ⟨Y,hy,y,q,v,yy,gq,yq,vv⟩ := (cut t).mp ht
    obtain_dep ⟨W',hw',xw,yw⟩ := dir X hx Y hy
    obtain_dep ⟨r,hr,uv⟩ := fiber_union Z hw py ord names step big reg gen va vt vp gb
      (ed _ hw') ι inj all (s' := s) (t' := t) ⟨x,p,u,xw _ xx,gp,xp,vu⟩
        ⟨y,q,v,yw _ yy,gq,yq,vv⟩
    exact ⟨r,(cut _).mpr ⟨W',hw',hr⟩,fun x h => (uv x).mpr (.inl h),fun x h => (uv x).mpr (.inr h)⟩
  obtain_dep ⟨U',cyl'⟩ := tube ez P' (ι n) (ι a)
  have py' := rand.2.1.1
  have ex := expand_tube Z hw py ez ι inj all py' hn cyl cyl'
  obtain_dep ⟨s,hs,maj⟩ := directed_majority ez nat rand sub pred
    (clopen_tube ((mem').mpr hn) cyl') (tube_positive ez nat py' ((mem').mpr hn) cyl') join
  obtain_dep ⟨Y,hy,sy⟩ := (cut _).mp hs
  exact ⟨Y,hy,(witness_in_fiber Z ord step reg gen (ed _ hy) ι chk).mpr
    ⟨s,sy,(majority_iff ez py' ex).mpr maj⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
