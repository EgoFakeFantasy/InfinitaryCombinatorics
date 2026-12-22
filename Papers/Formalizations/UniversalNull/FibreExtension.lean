import Formalizations.UniversalNull.FibreDiagonal
import Formalizations.UniversalNull.TwinProjection
import YesMetaZFC.Model.Forcing.TwoStep.Names.Isomorphism
import YesMetaZFC.Model.Forcing.TwoStep.Names.Check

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
    {Ξ : (atD Ω).Domain → Prop} (gg : Generic_d (atD Ω) P' S' P' Ξ)
local_alias "atP" => extension_l (atD Ω) (preserves_zf_l od zf gen) P' S' P' Ξ


/-- The factorization over the projected generic, with simultaneous evaluation of
all names. Fix the diagonal before the second generic is chosen. -/
def FactorsNames (C S X F : M.Domain) (G : M.Domain → Prop)
    (e : M.Domain → (atD Ω).Domain) (P' S' : (atD Ω).Domain) (Ξ : (atD Ω).Domain → Prop) : Prop :=
  ∃ m : (extension_l M zf C S C G).Domain → (atP).Domain,
    (∀ x y, (extension_l M zf C S C G).mem x y ↔ (atP).mem (m x) (m y)) ∧
    Function.Injective m ∧ Function.Surjective m ∧
    (∀ x a, Gval_d M C S C G x a ↔ Gval_d (atD Ω) P' S' P' Ξ (e x) (m a)) ∧
    ∀ a s t, Qval_d M C S C G s a → Nmap_d M F s t →
      Curry_val_d M zf D V D X Ω P' S' Ξ t (m a)

include oc pr hb top chk inj full src op small gg in
theoremₛ fibre_name_values (nm : FibreName_d M D b f A) (ct : Check_d M b S T)
    (step : Two_step_d M D V D b A T W X Y) (big : Cond_order_d M X Y X)
    (rule : ∀ p x, ent p x F ↔ M.mem p C ∧
      ∃ i t, ent p i f ∧ Check_d M b p t ∧ KPair_d M x i t)
    (map : Dmap_d C S C X Y X F) :
    let G := fun p => Ξ (e p)
    Generic_d M C S C G ∧ FactorsNames Z od gen C S X F G e P' S' Ξ := by
  obtain_dep ⟨U,va⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  obtain_dep ⟨i,gi⟩ := gen.inhabited
  have gb := gen.upward _ _ gi hb (top _ (gen.proper _ gi).1)
  have ez := preserves_zfc_l od Z gen
  have eq : U = P' := by
    apply ez.1.eq_of_same_members
    intro y
    refine (fibre_value Z od gen hb nm e chk va y).trans (Iff.trans ?_ (src y).symm)
    exact ⟨fun ⟨p,j,pj,gj,eq⟩ => ⟨p,pr.1.input_mem_of_pairMember pj,⟨j,pj,gj⟩,eq⟩,
      fun ⟨p,_,⟨j,pj,gj⟩,eq⟩ => ⟨p,j,pj,gj,eq⟩⟩
  subst U
  have order x y (hx : (atD Ω).mem x P') (hy : (atD Ω).mem y P') :
      Entry_d (atD Ω) x y (e S) ↔ Entry_d (atD Ω) x y S' := by
    obtain_dep ⟨p,_,_,rfl⟩ := (src _).mp hx
    obtain_dep ⟨q,_,_,rfl⟩ := (src _).mp hy
    exact (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).symm.trans
      (op _ _ hx hy).symm
  have compose := (two_step_compose_l od zf gen step big gb va (chk _ _ ct)
    ((generic_order_l order Ξ).mpr gg)).1
  have same : Pull_generic_d M F (Compose_generic_d M D V D X Ω Ξ) = fun p => Ξ (e p) := by
    funext p
    apply propext
    constructor
    · rintro ⟨x,px,_,j,s,y,xs,_,vy,gy⟩
      obtain_dep ⟨_,k,t,_,cp,xt⟩ := (rule _ _).mp px
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xs xt
      exact (qval_unique_l (chk _ _ cp) vy).symm ▸ gy
    intro gp
    obtain_dep ⟨q,hq,⟨j,qj,gj⟩,eq⟩ := (src _).mp (gg.proper _ gp).1
    obtain rfl := inj eq
    obtain_dep ⟨x,px⟩ := map.total _ hq (proper Z hq)
    obtain_dep ⟨_,k,t,qk,cq,xt⟩ := (rule _ _).mp px
    have gk := pr.1.1.2 _ _ _ qj qk ▸ gj
    exact ⟨x,px,(map.domain _ _ px).2.1,k,t,_,xt,gk,chk _ _ cq,gp⟩
  have reg := map.regular_l big
  obtain_dep ⟨d,hd⟩ := compose.inhabited
  have hit := reg.dense_hit_l zf big compose hd (fun q hq => map.dense q hq.1 hq.2.1)
  have g := reg_generic_l oc big zf reg compose hit
  obtain_dep ⟨m,values,mem,mi,mo⟩ := two_step_iso_l od zf gen step big va (chk _ _ ct)
    order small gg gb
  have ground := curry_ground_l od zf gen step small gg compose m values mi gb e chk
  dsimp only
  rw [← same]
  obtain_dep ⟨j,jv,jr,ji,jo,jg⟩ := reg.dense_ground_values_l zf oc big map.functional compose hd
    (fun q hq => map.dense q hq.1 hq.2.1)
  exact ⟨g,fun x => m (j x),fun x y => (jr _ _).trans (mem _ _),mi.comp ji,mo.comp jo,
    fun _ _ => (jg _ _).trans (ground _ _),fun _ _ _ v h => values _ _ (jv _ _ _ v h)⟩

include oc pr hb top chk inj full src op small gg in
theoremₛ fibre_extension (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    let G := fun p => Ξ (e p)
    Generic_d M C S C G ∧
      Miso_over_d (extension_l M zf C S C G) atP
        (Gval_d M C S C G) (fun a => Gval_d (atD Ω) P' S' P' Ξ (e a)) := by
  obtain_dep ⟨A,T,W,X,Y,nm,ct,step,big⟩ := fibre_iteration Z od oc pr hb enum onto
  obtain_dep ⟨F,_,rule,map⟩ := fibre_diagonal Z od pr top nm ct step big
  obtain_dep ⟨g,m,rel,mi,mo,over,_⟩ := fibre_name_values Z od oc pr gen hb top e chk inj full
    src op small gg nm ct step big rule map
  exact ⟨g,m,rel,mi,mo,over⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
