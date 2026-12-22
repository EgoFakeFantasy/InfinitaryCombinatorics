import Formalizations.UniversalNull.ConditionTrials

/-! Transport old panels and old trial sets. Only the elements of
the old panel are preserved. The ambient powerset is taken anew. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
local_alias "target" => kpair_interpretation_l N₁ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj full
open YesMetaZFC.SetTheory.Internal
include Z Z' inj full

theoremₛ check_state (alg : BooleanZF.Cba_d pairs A R o) (st : State_d pairs A R o U) :
    State_d target (e A) (e R) (e o) (e U) := by
  have ord := Birth.order Z' (checked_algebra Z Z' e inj full alg)
  obtain ⟨x,hx⟩ := st.1.2.2.1
  refine ⟨⟨(image_subset_iff_l e inj full).mpr st.1.1,fun h => st.1.2.1 ((mem).mp h),
    ⟨e x,(mem).mpr hx⟩,?_⟩,?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := (full U _).mp ha
    obtain ⟨j,hj,rfl⟩ := (full U _).mp hb
    obtain ⟨d,du,di,dj⟩ := st.1.2.2.2 _ hi _ hj
    exact ⟨e d,(mem).mpr du,(edge _ _ _).mp di,(edge _ _ _).mp dj⟩
  · intro a ha b hb ab
    obtain ⟨i,hi,rfl⟩ := (full U _).mp ha
    obtain ⟨j,hj,rfl⟩ := (full A _).mp hb
    exact (mem).mpr (st.2.1 _ hi _ hj ((edge _ _ _).mpr ab))
  · intro a ha b hb t meet
    obtain ⟨i,hi,rfl⟩ := (full A _).mp ha
    obtain ⟨j,hj,rfl⟩ := (full A _).mp hb
    obtain ⟨d,md⟩ := alg.meet i j hi hj
    have eq := (checked_meet Z Z' e inj full md).unique_l target ord meet
    subst t
    exact (mem).trans ((st.2.2.1 i hi j hj d md).trans (and_congr (mem).symm (mem).symm))
  intro a ha t neg
  obtain ⟨i,hi,rfl⟩ := (full A _).mp ha
  obtain ⟨d,nd⟩ := alg.imp i o hi alg.bot_mem
  have eq := (checked_imp Z Z' e inj full alg hi nd).unique_l target ord neg
  subst t
  exact (mem).trans ((st.2.2.2 _ hi _ nd).trans (not_congr (mem).symm))

theoremₛ check_panel (alg : BooleanZF.Cba_d pairs A R o) (pan : Panel_d pairs A R o J F) :
    Panel_d target (e A) (e R) (e o) (e J) (e F) := by
  obtain ⟨P,pw,ff,states⟩ := pan
  have all i u (iu : Entry_d N₁ i u (e F)) : State_d target (e A) (e R) (e o) u := by
    obtain ⟨j,U,ju,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full iu
    exact check_state Z Z' e inj full alg (states j U ju)
  have fn : N₁.IsSetFunctionFromTo target (e F) (e J) (e P) := image_function_l e inj full ff
  obtain ⟨Q,pq⟩ := ZF.exists_powerSet (ZFC.models_zf_l Z') (e A)
  refine ⟨Q,pq,⟨fn.1,fn.2.1,?_⟩,all⟩
  intro i hi
  obtain ⟨u,_,iu⟩ := fn.2.2 _ hi
  exact ⟨u,(pq u).mpr (all i u iu).1.1,iu⟩

theoremₛ check_vote :
    Vote_d N₁ (e F) (e x) (e j) ↔ Vote_d M F x j := by
  constructor
  · rintro ⟨v,jv,xv⟩
    obtain ⟨i,U,iu,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full jv
    exact ⟨U,inj eq ▸ iu,(mem).mp xv⟩
  exact fun ⟨U,ju,xu⟩ => ⟨e U,(edge _ _ _).mp ju,(mem).mpr xu⟩

theoremₛ check_slice (h : Slice_d M F x D X) : Slice_d N₁ (e F) (e x) (e D) (e X) := by
  intro a
  constructor
  · intro ha
    obtain ⟨j,hj,rfl⟩ := (full X _).mp ha
    obtain ⟨jd,v⟩ := (h j).mp hj
    exact ⟨(mem).mpr jd,(check_vote Z Z' e inj full).mpr v⟩
  rintro ⟨ad,v⟩
  obtain ⟨j,jd,rfl⟩ := (full D _).mp ad
  exact (mem).mpr ((h j).mpr ⟨jd,(check_vote Z Z' e inj full).mp v⟩)

theoremₛ check_enough (h : Enough_d pairs F n x D) :
    Enough_d target (e F) (e n) (e x) (e D) := by
  intro v cut
  obtain ⟨X,sx⟩ := slice_exists Z F x D
  have eq := slice_unique Z' cut (check_slice Z Z' e inj full sx)
  subst v
  obtain ⟨Y,p,f,ff⟩ := h X sx
  exact ⟨e Y,image_product_l e inj full p,e f,image_injection_l e inj full ff⟩

theoremₛ check_often (h : Often_d pairs H F n x y) :
    Often_d target (e H) (e F) (e n) (e x) (e y) := by
  obtain ⟨W,wh,ok⟩ := h
  refine ⟨e W,(mem).mpr wh,?_⟩
  intro v hv u su
  obtain ⟨D,dw,rfl⟩ := (full W v).mp hv
  obtain ⟨Y,sy⟩ := slice_exists Z F y D
  have eq := slice_unique Z' su (check_slice Z Z' e inj full sy)
  subst u
  exact check_enough Z Z' e inj full (ok D dw Y sy)

omit Z' in
theoremₛ check_refines (tr : Trials_d pairs w J I H) : Refines_d N₁ (e H) := by
  refine ⟨⟨e I,(mem).mpr tr.2.1.2.1⟩,?_⟩
  intro u hu v hv
  obtain ⟨U,uh,rfl⟩ := (full H _).mp hu
  obtain ⟨V,vh,rfl⟩ := (full H _).mp hv
  obtain ⟨W,wh,wu,wv⟩ := tr.2.1.2.2.2 U V uh vh
  exact ⟨e W,(mem).mpr wh,(image_subset_iff_l e inj full).mpr wu,(image_subset_iff_l e inj full).mpr wv⟩

theoremₛ available_on_trace {G K : N₁.Domain} (space : TrialSpace_d target (e w) (e J) K)
    (sub : N₁.MemberSubset G (e A))
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : ∀ x, N₁.mem (e x) G → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x) : Available_d N₁ (e F) G (e H) K := by
  intro y yg v vh
  obtain ⟨x,_,rfl⟩ := (full A y).mp (sub y yg)
  obtain ⟨V,hv,rfl⟩ := (full H v).mp vh
  obtain ⟨n,_,W,wh,ok⟩ := pos x yg
  obtain ⟨D,di,dv,dw⟩ := common_trial ultra hv wh
  obtain ⟨dj,fd,j,jd⟩ := tr.1 D di
  obtain ⟨X,sx⟩ := slice_exists Z F x D
  obtain ⟨Y,prod,f,ff⟩ := ok D dw X sx
  obtain ⟨a,ay,_⟩ := ff.1.2.2 j jd
  obtain ⟨_,_,u,ux,_⟩ := (prod a).mp ay
  obtain ⟨k,hk,g,gg⟩ := slice_fin Z fd sx
  exact ⟨e D,(mem).mpr dv,e X,(space _).mpr
    ⟨(image_subset_iff_l e inj full).mpr (fun i h => dj i (slice_sub sx i h)),
      ⟨e k,(mem).mpr hk,e g,image_injection_l e inj full gg⟩,e u,(mem).mpr ux⟩,
    check_slice Z Z' e inj full sx⟩

theoremₛ check_available {G K : N₁.Domain} (space : TrialSpace_d target (e w) (e J) K)
    (sub : N₁.MemberSubset G (e A)) (miss : ¬ N₁.mem (e o) G)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Samples.Positive_d pairs w A o H F) : Available_d N₁ (e F) G (e H) K := by
  exact available_on_trace Z Z' e inj full space sub tr ultra (fun x hx =>
    pos x ((mem).mp (sub _ hx)) (fun eq => miss (eq ▸ hx)))

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
