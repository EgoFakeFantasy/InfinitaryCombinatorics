import Formalizations.UniversalNull.CheckedAtomic
import YesMetaZFC.Model.Forcing.Boolean.GroundGeneric
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! A generic over the larger model restricts to a generic over the smaller one. Evaluating the checked names gives a full membership embedding of the two extensions. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M B R B)
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ)
local_alias "Old" => extension_l M zf B R B (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι B) (ι R) (ι B) Ξ
local_alias "qv" => Qval_d M B R B (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι B) (ι R) (ι B) Ξ

include Z Z' inj full gg

theoremₛ old_generic : Generic_d M B R B (fun p => Ξ (ι p)) := by
  refine ⟨fun p hp => ⟨(im).mp (gg.proper _ hp).1,fun eq => (gg.proper _ hp).2 (congrArg ι eq)⟩,?_,
    fun _ _ hp hq pq => gg.upward _ _ hp ((im).mpr hq) ((edge _ _ _).mp pq),?_,?_⟩
  · obtain_dep ⟨x,hx⟩ := gg.inhabited
    obtain_dep ⟨p,_,rfl⟩ := (full _ _).mp (gg.proper _ hx).1
    exact ⟨p,hx⟩
  · intro p q hp hq
    obtain_dep ⟨x,hx,xp,xq⟩ := gg.directed _ _ hp hq
    obtain_dep ⟨r,_,rfl⟩ := (full _ _).mp (gg.proper _ hx).1
    exact ⟨r,hx,(edge _ _ _).mpr xp,(edge _ _ _).mpr xq⟩
  intro p hp D dense
  obtain_dep ⟨x,hx,xd⟩ := gg.meets _ hp _ ((image_dense_set_kp_l Z'.1 ι inj full kp).mpr dense)
  obtain_dep ⟨r,rd,rfl⟩ := (full _ _).mp xd
  exact ⟨r,hx,rd⟩

include ord
theoremₛ checked_value_eq {x y : (Old).Domain} {a d : (New).Domain}
    (xs : qv s x) (yt : qv t y) (as' : qv' (ι s) a) (dt : qv' (ι t) d) :
    x = y ↔ a = d := by
  have g := old_generic Z Z' ι inj full gg
  have ord' := image_cond_order_l kp Z'.1 ι inj full ord
  rw [← qval_eq_l ord zf g xs yt,← qval_eq_l ord' (ZFC.models_zf_l Z') gg as' dt]
  constructor
  · rintro ⟨p,gp,eq⟩
    exact ⟨ι p,gp,(checked_equality Z Z' ι inj full (qval_name_l xs) (qval_name_l yt) eq.1).mp eq⟩
  rintro ⟨v,gv,eq⟩
  obtain_dep ⟨p,hp,rfl⟩ := (full _ _).mp eq.1
  exact ⟨p,gv,(checked_equality Z Z' ι inj full (qval_name_l xs) (qval_name_l yt) hp).mpr eq⟩

theoremₛ checked_extension :
    ∃ j : (Old).Domain → (New).Domain, Function.Injective j ∧
      (∀ a v, (New).mem v (j a) ↔ ∃ x, (Old).mem x a ∧ j x = v) ∧
      ∀ s a, qv s a → qv' (ι s) (j a) := by
  have g := old_generic Z Z' ι inj full gg
  have ord' := image_cond_order_l kp Z'.1 ι inj full ord
  have all (x : (Old).Domain) : ∃ a : (New).Domain, ∃ s, qv s x ∧ qv' (ι s) a := by
    obtain_dep ⟨s,ns,xs⟩ := value_name_l x
    obtain_dep ⟨a,va⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) (checked_name Z Z' ι inj full ns)
    exact ⟨a,s,xs,va⟩
  obtain_dep ⟨j,hj⟩ := Classical.axiomOfChoice all
  have val s x (xs : qv s x) : qv' (ι s) (j x) := by
    obtain_dep ⟨t,xt,v⟩ := hj x
    obtain_dep ⟨a,va⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ)
      (checked_name Z Z' ι inj full (qval_name_l xs))
    exact (checked_value_eq Z Z' ι inj full ord gg xs xt va v).mp rfl ▸ va
  refine ⟨j,?_,?_,val⟩
  · intro x y eq
    obtain_dep ⟨s,xs,v⟩ := hj x
    obtain_dep ⟨t,yt,u⟩ := hj y
    exact (checked_value_eq Z Z' ι inj full ord gg xs yt v u).mpr eq
  intro x y
  obtain_dep ⟨s,xs,v⟩ := hj x
  refine (qval_mem_l ord' (ZFC.models_zf_l Z') gg (y := y) v).trans ?_
  constructor
  · rintro ⟨u,r,ur,gr,vy⟩
    obtain_dep ⟨t,p,tp,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full ur
    obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p))
      (name_entry_l M (qval_name_l xs) tp).1
    exact ⟨a,(qval_mem_l ord zf g xs).mpr ⟨t,p,tp,gr,va⟩,qval_unique_l (val _ _ va) vy⟩
  rintro ⟨a,ax,rfl⟩
  obtain_dep ⟨t,p,tp,gp,va⟩ := (qval_mem_l ord zf g xs).mp ax
  exact ⟨ι t,ι p,(edge _ _ _).mp tp,gp,val _ _ va⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
