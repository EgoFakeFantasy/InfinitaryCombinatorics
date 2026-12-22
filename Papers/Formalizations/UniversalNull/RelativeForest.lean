import Formalizations.UniversalNull.Paste
import Formalizations.UniversalNull.QuotientDomain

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
    (os : Cond_order_d M s R s) (hb : M.mem b s) (high : ∀ p, M.mem p s → ent p b R)
    (covers : ∀ r, M.mem r v → ∃ q, ent b q G ∧ ent r q L)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RelativeForest_d / relativeForest_m (t D J w s G R b Y) bound in M using I₀ :=
  ⟪∃ P X Q V, Formula.satisfies_isPowerSet_iff(P,w) ∧
    (∀ p, p ∈ Q ↔ p ∈ s ∧ ∃ q ∈ Y, entry_sat_l(p,q,G)) ∧
    (∀ p q, entry_sat_l(p,q,V) ↔ p ∈ Q ∧ q ∈ Q ∧ entry_sat_l(p,q,R)) ∧
    b ∈ Q ∧ cond_order_sat_l(Q,V,Q) ∧ Forest.system_sat_l(w,P,X,Q,V,b,D,J) ∧
    cond_order_sat_l(D,J,D) ∧ top_sat_l(D,J,t)⟫

variable {N₀ : Structure.{u}} (zn : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ p, M.mem p x ∧ ι p = y)
    {Γ : M.Domain → Prop} (bg : Generic_d M v L v Γ)
    {Y' : N₀.Domain} (gs : ∀ y, N₀.mem y Y' ↔ ∃ p, Γ p ∧ ι p = y)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) zn.1

include Z zn inj all gs in
theoremₛ relative_live {Q' : N₀.Domain}
    (sel : ∀ p, N₀.mem p Q' ↔ N₀.mem p (ι s) ∧ ∃ q, N₀.mem q Y' ∧ Entry_d N₀ p q (ι G)) :
    ∀ y, N₀.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y := by
  intro y
  constructor
  · intro hy
    obtain_dep ⟨sy,q,hq,yq⟩ := (sel y).mp hy
    obtain_dep ⟨p,hp,rfl⟩ := (all _ _).mp sy
    obtain_dep ⟨r,gr,rfl⟩ := (gs _).mp hq
    exact ⟨p,hp,⟨r,(edge _ _ _).mpr yq,gr⟩,rfl⟩
  rintro ⟨p,hp,⟨q,pq,gq⟩,rfl⟩
  exact (sel _).mpr ⟨(image_member_l ι inj all).mpr hp,ι q,(gs _).mpr ⟨q,gq,rfl⟩,(edge _ _ _).mp pq⟩

include Z hw os hb high covers zn inj all bg gs in
theoremₛ relative_forest (fg : fn G s v) :
    ∃ D J t, RelativeForest_d (pairing zn) t D J (ι w) (ι s) (ι G) (ι R) (ι b) Y' := by
  let S' := ι s
  let G' := ι G
  obtainₛ Q,sel := ⟪p ∈ S' | ∃ q ∈ Y', entry_sat_l(p,q,G')⟫
  have live := relative_live Z zn ι inj all gs sel
  obtain_dep ⟨r,gr⟩ := bg.inhabited
  obtain_dep ⟨q,bq,rq⟩ := covers _ (bg.proper _ gr).1
  have bq' := (live _).mpr ⟨b,hb,⟨q,bq,bg.upward _ _ gr (fg.output_mem_of_pairMember bq) rq⟩,rfl⟩
  obtain_dep ⟨V,rel⟩ := choose_restriction zn Q (ι R)
  obtain_dep ⟨V₀,o₀,l₀⟩ := quotient_order Z zn ι inj all live os
  have equiv x y (hx : N₀.mem x Q) (hy : N₀.mem y Q) : Entry_d N₀ x y V ↔ Entry_d N₀ x y V₀ := by
    obtain_dep ⟨p,_,_,rfl⟩ := (live _).mp hx
    obtain_dep ⟨u,_,_,rfl⟩ := (live _).mp hy
    exact (rel _ _).trans ((and_iff_right hx).trans ((and_iff_right hy).trans
      ((edge _ _ _).symm.trans (l₀ _ _ hx hy).symm)))
  have oq : Cond_order_d N₀ Q V Q :=
    ⟨fun p hp => (equiv _ _ hp hp).mpr (o₀.refl _ hp),
      fun p q r hp hq hr pq qr => (equiv _ _ hp hr).mpr
        (o₀.trans _ _ _ hp hq hr ((equiv _ _ hp hq).mp pq) ((equiv _ _ hq hr).mp qr)),
      fun _ _ bad => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zn)) Q
        ((rel _ _).mp bad).2.1).elim⟩
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l zn)) hw
  obtain_dep ⟨P',pp⟩ := ZF.exists_powerSet (ZFC.models_zf_l zn) (ι w)
  obtain_dep ⟨X,D,J,sys⟩ := Forest.build zn (ι w) P' Q V (ι b)
  obtain_dep ⟨t,ht,top⟩ := Forest.top zn sys nat bq' (by
    intro x hx
    obtain_dep ⟨p,hp,_,rfl⟩ := (live _).mp hx
    exact (rel _ _).mpr ⟨hx,bq',(edge _ _ _).mp (high p hp)⟩)
  exact ⟨D,J,t,P',X,Q,V,pp,sel,rel,bq',oq,sys,Forest.order zn sys oq,ht,top⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
