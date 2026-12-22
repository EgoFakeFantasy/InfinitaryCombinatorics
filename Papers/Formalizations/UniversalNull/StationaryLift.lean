import Formalizations.UniversalNull.DiagonalMap

/-! An arbitrary named automorphism of the second forcing lifts while fixing the base. -/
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
open Forest Insertion BooleanZF Support
open RandomInput
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum) (ord : Cond_order_d M B R B)
    (top : ∀ p, M.mem p B → ent p b R) (na : Name_d M B A) (nt : Name_d M B T)
    (pool : Name_pool_d M B A t W) (step : Two_step_d M B R B b A T W C S)
    (id : ∀ p q, ent p q g ↔ M.mem p B ∧ q = p) (motion : FibreAut_d M B R A T H)

include Z id step in
theoremₛ stationary_match (xy : RandomInput.Match_d M B R C g H x y) :
    ∃ p s u, KPair_d M x p s ∧ KPair_d M y p u ∧ Rel_force_d M B R B H p s u := by
  obtain_dep ⟨hx,_,p,s,q,u,v,xp,yq,pq,sv,vu⟩ := xy
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  obtain ⟨_,rfl⟩ := (id p q).mp pq
  obtain rfl := nmap_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ sv (nmap_identity_l zf id ns)
  exact ⟨_,_,u,xp,yq,vu⟩

include Z enum onto ord top na nt pool step id motion in
theoremₛ fibre_forward (hx : M.mem x C) : ∃ y, M.mem y C ∧ RandomInput.Match_d M B R C g H x y := by
  obtain_dep ⟨p,s,xp,hs,hp,mem⟩ := (step.conditions x).mp hx
  have ns : Name_d M B s := ⟨W,hs,step.closed⟩
  obtain_dep ⟨u,y,yp,hy,su⟩ :=
    image_in_pool_of_names Z enum onto ord top pool step motion na nt hp.1 ns mem
  exact ⟨y,hy,hx,hy,p,s,p,u,s,xp,yp,(id _ _).mpr ⟨hp.1,rfl⟩,nmap_identity_l zf id ns,su⟩

include Z enum onto ord top na nt pool step id motion in
theoremₛ fibre_backward (hy : M.mem y C) : ∃ x, RandomInput.Match_d M B R C g H x y := by
  obtain_dep ⟨p,u,yp,hu,hp,mem⟩ := (step.conditions y).mp hy
  obtain_dep ⟨s,x,xp,hx,su⟩ :=
    preimage_in_pool_of_names Z enum onto ord top pool step motion na nt hp.1 ⟨W,hu,step.closed⟩ mem
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  exact ⟨x,hx,hy,p,s,p,u,s,xp,yp,(id _ _).mpr ⟨hp.1,rfl⟩,nmap_identity_l zf id ns,su⟩

include Z enum onto ord na nt step id motion in
theoremₛ fibre_order (xy : RandomInput.Match_d M B R C g H x y)
    (ad : RandomInput.Match_d M B R C g H a d) : ent x a S ↔ ent y d S := by
  obtain_dep ⟨p,s,u,xp,yp,su⟩ := stationary_match Z step id xy
  obtain_dep ⟨i,l,k,ai,di,lk⟩ := stationary_match Z step id ad
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp xy.1).1,step.closed⟩
  have nl : Name_d M B l := ⟨W,((two_step_mem_l step ai).mp ad.1).1,step.closed⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yp).mp xy.2.1).1,step.closed⟩
  have nk : Name_d M B k := ⟨W,((two_step_mem_l step di).mp ad.2.1).1,step.closed⟩
  rw [two_step_le_l step xy.1 ad.1 xp ai,two_step_le_l step xy.2.1 ad.2.1 yp di]
  apply and_congr_right
  intro pi
  have hi := ((two_step_mem_l step di).mp ad.2.1).2.1.1
  have lk' := (rel_force_regular_l ord zf motion.1 nl nk).1 i p hi pi lk
  exact aut_order_of_names Z enum onto ord motion na nt pi.1 ns nl nu nk su lk'

include Z enum onto ord top na nt pool step id motion in
theoremₛ stationary_lift (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z) :
    ∃ h, Diagonal_d pairs B R C g H D V h :=
  diagonal_lift_of_matches Z (fibre_forward Z enum onto ord top na nt pool step id motion)
    (fibre_backward Z enum onto ord top na nt pool step id motion)
    (fibre_order Z enum onto ord na nt step id motion) big reg

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
