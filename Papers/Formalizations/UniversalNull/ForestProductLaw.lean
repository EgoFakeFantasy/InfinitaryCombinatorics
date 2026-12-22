import Formalizations.UniversalNull.ForestMotionName

/-! Composition on the common prefix. Pullback reverses the order of the two condition maps. -/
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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    {f₁ f₂ f₃ h₁ h₂ h₃ H₁ H₂ H₃ : M.Domain}
    (id : ∀ p q, ent p q g ↔ M.mem p v ∧ q = p)
    (pool : Name_pool_d M v A t U) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (reg : Forest.Regular_d M C K Y O z)
    (fp : Pieces_d pairs w P X N f₁)
    (comp : ∀ k x l y, Prefix.Point_d M f₃ k x l y ↔ ∃ i a, Prefix.Point_d M f₁ k x i a ∧ Prefix.Point_d M f₂ i a l y)
    (one : ForestMotion_d M w P v L d A T f₁ H₁) (two : ForestMotion_d M w P v L d A T f₂ H₂)
    (three : ForestMotion_d M w P v L d A T f₃ H₃)

include ord hd top names onto prodX fp comp one two three in
theoremₛ reorder_force_product (hp : M.mem p v)
    (nx : Name_d M v x) (ny : Name_d M v y) (nz : Name_d M v z)
    (xy : Rel_force_d M v L v H₂ p x y) (yz : Rel_force_d M v L v H₁ p y z) :
    Rel_force_d M v L v H₃ p x z := by
  apply forced_relation Z enum onto ord hp three.1 nx nz
  intro Ω bg gp a c h₃ va vc v₃
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf bg (bg.upward _ _ gp hd (top p hp))
  have ez := preserves_zfc_l ord Z bg
  obtain_dep ⟨B',vb⟩ := name_value_l (R := L) (z := v) (U := Ω) names.1
  obtain_dep ⟨R',vr⟩ := name_value_l (R := L) (z := v) (U := Ω) names.2.1
  obtain_dep ⟨b,vb'⟩ := name_value_l (R := L) (z := v) (U := Ω) ny
  obtain_dep ⟨h₁,v₁⟩ := name_value_l (R := L) (z := v) (U := Ω) one.1
  obtain_dep ⟨h₂,v₂⟩ := name_value_l (R := L) (z := v) (U := Ω) two.1
  have r₁ := forest_motion_value Z ord one bg e chk vb vr v₁
  have r₂ := forest_motion_value Z ord two bg e chk vb vr v₂
  have r₃ := forest_motion_value Z ord three bg e chk vb vr v₃
  obtain ⟨ha,_,ab⟩ := (r₂.2 a b).mp ((rel_force_truth_l ord zf bg va vb' v₂).mp ⟨p,gp,xy⟩)
  obtain ⟨_,hc,bc⟩ := (r₁.2 b c).mp ((rel_force_truth_l ord zf bg vb' vc v₁).mp ⟨p,gp,yz⟩)
  refine (r₃.2 a c).mpr ⟨ha,hc,?_⟩
  intro k hk u hu l hl y hy uy t
  obtain_dep ⟨k₀,u₀,l₀,y₀,edge,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z ez e inj full uy
  obtain_dep ⟨j,r,ur,ry⟩ := (comp _ _ _ _).mp edge
  obtain ⟨_,_,hj,hr⟩ := point_domain Z prodX fp ur
  have hj' := (image_member_l e inj full).mpr hj
  have hr' := (image_member_l e inj full).mpr hr
  exact (bc _ hk _ hu _ hj' _ hr' ((image_piece_point Z ez e inj full).mpr ur) t).trans
    (ab _ hj' _ hr' _ hl _ hy ((image_piece_point Z ez e inj full).mpr ry) t)

include ord hd top names onto prodX id step fp comp one two three in
theoremₛ forest_match_product (xy : RandomInput.Match_d M v L C g H₂ x y)
    (yz : RandomInput.Match_d M v L C g H₁ y r) : RandomInput.Match_d M v L C g H₃ x r := by
  obtain_dep ⟨p,a,c,xp,yp,ac⟩ := stationary_match Z step id xy
  obtain_dep ⟨q,c',l,yq,rq,cl⟩ := stationary_match Z step id yz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yp yq
  obtain ⟨ha,hp,_⟩ := (two_step_mem_l step xp).mp xy.1
  have na : Name_d M v a := ⟨U,ha,step.closed⟩
  have nc : Name_d M v c := ⟨U,((two_step_mem_l step yp).mp yz.1).1,step.closed⟩
  have nl : Name_d M v l := ⟨U,((two_step_mem_l step rq).mp yz.2.1).1,step.closed⟩
  exact ⟨xy.1,yz.2.1,_,a,_,l,a,xp,rq,(id _ _).mpr ⟨hp.1,rfl⟩,nmap_identity_l zf id na,
    reorder_force_product Z ord hd top names enum onto prodX fp comp one two three hp.1 na nc nl ac cl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
