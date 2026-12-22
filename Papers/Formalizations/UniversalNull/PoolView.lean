import Formalizations.UniversalNull.SplitGraph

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
variable (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e)
    (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "ip" => kpair_interpretation_l (atD Ω) (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
variable (nm : FibreName_d M D b f A) (ct : Check_d M b S T)
    (step : Two_step_d M D V D b A T W X Y) (big : Cond_order_d M X Y X)
    (rule : ∀ p x, ent p x F ↔ M.mem p C ∧
      ∃ i t, ent p i f ∧ Check_d M b p t ∧ KPair_d M x i t)
    (map : Dmap_d C S C X Y X F)

/-- One graph in the first extension. Each second generic induces one
isomorphism that reads every name on the graph simultaneously. -/
def PoolView {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (C S E : M.Domain) (P₁ S₁ H : N₁.Domain) : Prop :=
  (∀ t, M.mem t E → ∃ y, Entry_d N₁ (ι t) y H) ∧
  (∀ x y, Entry_d N₁ x y H → Name_d N₁ P₁ y) ∧
  (∀ x y z, Entry_d N₁ x y H → Entry_d N₁ x z H → y = z) ∧
  ∀ Ξ, Generic_d N₁ P₁ S₁ P₁ Ξ →
    let G := fun p => Ξ (ι p)
    let src := extension_l M zf C S C G
    let dst := extension_l N₁ (ZFC.models_zf_l Z') P₁ S₁ P₁ Ξ
    Generic_d M C S C G ∧ ∃ m : src.Domain → dst.Domain,
      (∀ x y, src.mem x y ↔ dst.mem (m x) (m y)) ∧ Function.Injective m ∧ Function.Surjective m ∧
      (∀ x a, Gval_d M C S C G x a ↔ Gval_d N₁ P₁ S₁ P₁ Ξ (ι x) (m a)) ∧
      ∀ a s v, Qval_d M C S C G s a → Entry_d N₁ (ι s) v H → Qval_d N₁ P₁ S₁ P₁ Ξ v (m a)

include oc pr hb top chk inj full src op small in
theoremₛ pool_view (enum : Nat → M.Domain) (onto : Function.Surjective enum) (E : M.Domain) :
    ∃ H, PoolView Z ez e C S E P' S' H := by
  obtain_dep ⟨A,T,W,X,Y,nm,ct,step,big⟩ := fibre_iteration Z od oc pr hb enum onto
  obtain_dep ⟨F,_,rule,map⟩ := fibre_diagonal Z od pr top nm ct step big
  obtain_dep ⟨H,law⟩ := split_graph Z od gen e chk inj full step F E
  obtain_dep ⟨U,va⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  have eq : U = P' := by
    apply (ez).1.eq_of_same_members
    intro y
    refine (fibre_value Z od gen hb nm e chk va y).trans (Iff.trans ?_ (src y).symm)
    exact ⟨fun ⟨p,j,pj,gj,eq⟩ => ⟨p,pr.1.input_mem_of_pairMember pj,⟨j,pj,gj⟩,eq⟩,
      fun ⟨p,_,⟨j,pj,gj⟩,eq⟩ => ⟨p,j,pj,gj,eq⟩⟩
  subst U
  refine ⟨H,?_,?_,?_,?_⟩
  · intro t ht
    obtain_dep ⟨v,tv⟩ := split_total Z step Ω F t
    exact ⟨v,(law _ _).mpr ⟨t,ht,rfl,tv⟩⟩
  · intro x y xy
    obtain_dep ⟨_,_,_,sp⟩ := (law _ _).mp xy
    exact split_name Z od gen step map va sp
  · intro x y z xy xz
    obtain_dep ⟨p,_,rfl,py⟩ := (law _ _).mp xy
    obtain_dep ⟨q,_,eq,qz⟩ := (law _ _).mp xz
    have qp := inj eq
    subst q
    exact split_unique Z py qz
  intro Ξ gg
  obtain_dep ⟨g,m,rel,mi,mo,over,vals⟩ := fibre_name_values Z od oc pr gen hb top e chk inj full
    src op small gg nm ct step big rule map
  refine ⟨g,m,rel,mi,mo,over,?_⟩
  intro a s v sa sv
  obtain_dep ⟨p,_,eq,t,u,n,c,uv⟩ := (law _ _).mp sv
  have ps := inj eq
  subst p
  obtain_dep ⟨j,b,cj,jb,bm⟩ := vals _ _ _ sa n
  have ju := curry_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ _ cj c
  subst j
  exact qval_unique_l jb uv ▸ bm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
