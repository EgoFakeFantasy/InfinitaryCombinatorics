import Formalizations.UniversalNull.ThreadRaise
import Formalizations.UniversalNull.RateHistory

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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable (threads : ThreadUnion_d pairs θ E A X)

section
variable (M : Structure.{u})
set_predicate BelowThread_d / belowThread_m (θ E x y) in M :=
  ⟪∀ i ∈ θ, ∀ D V p q, orderAt_sat_l(E,i,D,V) → entry_sat_l(i,p,x) → entry_sat_l(i,q,y) →
    entry_sat_l(p,q,V)⟫

set_predicate ThreadOrder_d / threadOrder_m (θ E X R) in M :=
  ⟪∀ x y, entry_sat_l(x,y,R) ↔ x ∈ X ∧ y ∈ X ∧ BelowThread_d(θ,E,x,y)⟫
end

include threads

theoremₛ thread_at (hx : M.mem x X) (hi : M.mem i θ) : ∃ p, ent i p x := by
  obtain_dep ⟨_,_,_,_,th⟩ := (threads x).mp hx
  exact thread_value Z th hi

theoremₛ coordinate_unique (hx : M.mem x X) (ip : ent i p x) (iq : ent i q x) : p = q := by
  obtain_dep ⟨_,_,_,_,⟨_,fx⟩,_⟩ := (threads x).mp hx
  exact fx.1.2 _ _ _ ip iq

include line

theoremₛ coordinate_mem (hx : M.mem x X) (e : OrderAt_d M E i D V) (ip : ent i p x) :
    M.mem p D := by
  obtain_dep ⟨k,hk,r,hr,t⟩ := (threads x).mp hx
  obtain_dep ⟨hi,rp⟩ := (t.2 _ _).mp ip
  obtain_dep ⟨q,hq,rq⟩ := chain_pass Z line hk hi hr
  obtain rfl := pass_unique Z line hk hi rp rq
  exact (point_at Z line e _).mp hq

theoremₛ later_thread (hi : M.mem i θ) (hx : M.mem x X) :
    ∃ j, M.mem j θ ∧ Active_d M i j ∧ ∃ q, PointAt_d M E j q ∧ StageThread_d pairs θ A j q x := by
  obtain_dep ⟨k,hk,p,hp,t⟩ := (threads x).mp hx
  rcases line.1.compare_eq_l Z.1 hi hk with rfl | ik | ki
  · exact ⟨i,hi,.inl rfl,p,hp,t⟩
  · exact ⟨k,hk,.inr ik,p,hp,t⟩
  obtain_dep ⟨f,L,a⟩ := bond _ hi _ ki
  obtain_dep ⟨q,hq,pq⟩ := chain_pass Z line hk hi hp
  exact ⟨i,hi,.inl rfl,q,hq,thread_raise Z line hi ki a ((pass_link Z line hi ki a).1.mp pq) t⟩

theoremₛ thread_poset (ord : ThreadOrder_d M θ E X R) : Cond_order_d M X R X := by
  constructor
  · intro x hx
    apply (ord _ _).mpr
    refine ⟨hx,hx,?_⟩
    intro i hi D V p q e ip iq
    obtain rfl := coordinate_unique Z threads hx ip iq
    exact (chain_order Z line hi e).refl _ (coordinate_mem Z line threads hx e ip)
  · intro x y z hx hy hz xy yz
    apply (ord _ _).mpr
    refine ⟨hx,hz,?_⟩
    intro i hi D V p r e ip ir
    obtain_dep ⟨q,iq⟩ := thread_at Z threads hy hi
    exact (chain_order Z line hi e).trans _ _ _ (coordinate_mem Z line threads hx e ip)
      (coordinate_mem Z line threads hy e iq) (coordinate_mem Z line threads hz e ir)
      (((ord _ _).mp xy).2.2 _ hi _ _ _ _ e ip iq) (((ord _ _).mp yz).2.2 _ hi _ _ _ _ e iq ir)
  exact fun x _ bad => (proper Z ((ord _ _).mp bad).2.1 rfl).elim

theoremₛ thread_order : ∃ R, ThreadOrder_d M θ E X R ∧ Cond_order_d M X R X := by
  obtainₛ R,gr,read := ⟪x,y ∈ X | belowThread_sat_l(θ,E,x,y)⟫ using pairs
  exact ⟨R,read,thread_poset Z line threads read⟩

variable (ord : ThreadOrder_d M θ E X R)
include ord

theoremₛ thread_mono (hi : M.mem i θ) (e : OrderAt_d M E i D V)
    (hp : M.mem p D) (hq : M.mem q D) (xt : StageThread_d pairs θ A i p x)
    (yt : StageThread_d pairs θ A i q y) (pq : ent p q V) : ent x y R := by
  apply (ord _ _).mpr
  refine ⟨(threads _).mpr ⟨i,hi,p,⟨D,V,e,hp⟩,xt⟩,(threads _).mpr ⟨i,hi,q,⟨D,V,e,hq⟩,yt⟩,?_⟩
  intro j hj U T a b u ja jb
  exact pass_mono Z line hi hj e u ((xt.2 _ _).mp ja).2 ((yt.2 _ _).mp jb).2 pq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
