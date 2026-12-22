import Formalizations.UniversalNull.VoterDigits

/-! Transfer a disjoint sum and the endpoint conditions using only
finitely many simultaneous readings in an actual extension. -/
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
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

theoremₛ transfer_join {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    (h : BooleanZF.Join_d pairs A R x y a) :
    BooleanZF.Join_d (kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z'))))
      (e A) (e R) (e x) (e y) (e a) := by
  refine ⟨(image_member_l e inj full).mpr h.1,?_⟩
  intro v hv
  obtain ⟨q,hq,rfl⟩ := (full A v).mp hv
  have ed := image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
  exact (ed a q R).symm.trans ((h.2 q hq).trans (and_congr (ed x q R) (ed y q R)))

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U) (hx : M.mem x A)
variable (real : Realizations Z D V w A R o L T)

include onto ord reg st in
theoremₛ three_hits (a : M.mem X U) (b : M.mem Y U) (c : M.mem W U) :
    ∃ Ω, Generic_d M D V D Ω ∧ (∃ p, Ω p ∧ M.mem p X) ∧
      (∃ p, Ω p ∧ M.mem p Y) ∧ (∃ p, Ω p ∧ M.mem p W) := by
  obtain ⟨Z₀,zu,zx,zy⟩ := st.1.2.2.2 _ a _ b
  obtain ⟨Ω,g,⟨q,gq,qz⟩,hit⟩ := two_hits Z enum onto ord reg st zu c
  exact ⟨Ω,g,⟨q,gq,((reg.2.2 _ _).mp zx).2.2 q qz⟩,⟨q,gq,((reg.2.2 _ _).mp zy).2.2 q qz⟩,hit⟩

include onto ord hw reg st hx real in
theoremₛ voter_sum (hy : M.mem y A) (dis : BooleanZF.Meet_d pairs A R x y o)
    (join : BooleanZF.Join_d pairs A R x y a) (xr : Reading_d pairs w T U x r)
    (ys : Reading_d pairs w T U y s) (at' : Reading_d pairs w T U a t) :
    RealSum_d pairs w r s t := by
  apply real_sum xr.1 ys.1 at'.1 (1+1 : Mesh Z hw)
  intro n
  let i := digit xr.1 n
  let j := digit ys.1 n
  let k := digit at'.1 n
  obtain ⟨X,xu,u⟩ := (xr.2 _ n.mem _ i.mem).mp (digit_entry xr.1 n)
  obtain ⟨Y,yu,v⟩ := (ys.2 _ n.mem _ j.mem).mp (digit_entry ys.1 n)
  obtain ⟨W,wu,q⟩ := (at'.2 _ n.mem _ k.mem).mp (digit_entry at'.1 n)
  obtain ⟨Ω,gen,h₀,h₁,h₂⟩ := three_hits Z enum onto ord reg st xu yu wu
  obtain ⟨ez,e,_,_,inj,full,_,law,read⟩ := real Ω gen
  obtain ⟨r',h₃⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  obtain ⟨s',h₄⟩ := law.1 _ ((image_member_l e inj full).mpr hy)
  obtain ⟨t',h₅⟩ := law.1 _ ((image_member_l e inj full).mpr join.1)
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have add := law.2.2 _ ((image_member_l e inj full).mpr hx) _ ((image_member_l e inj full).mpr hy)
    _ _ _ _ (checked_meet Z ez e inj full dis) (transfer_join Z ez e inj full join) h₃ h₄ h₅
  exact reflect_sum Z ez e inj full hw nat n i j k h₃.1 h₄.1 h₅.1 add
    ((read _ hx _ h₃ _ n.mem _ i.mem _ u).mp h₀)
    ((read _ hy _ h₄ _ n.mem _ j.mem _ v).mp h₁)
    ((read _ join.1 _ h₅ _ n.mem _ k.mem _ q).mp h₂)

include onto ord reg st hx real in
theoremₛ voter_endpoints (xr : Reading_d pairs w T U x r) (nk : ent n k r) :
    (x = o → ∀ i, ¬ M.mem i k) ∧ ((∀ y, M.mem y A → ent y x R) → k = n) := by
  have hn := xr.1.1.input_mem_of_pairMember nk
  have hk := xr.1.1.output_mem_of_pairMember nk
  obtain ⟨X,xu,m⟩ := (xr.2 n hn k hk).mp nk
  obtain ⟨Ω,gen,hit,_⟩ := two_hits Z enum onto ord reg st xu xu
  obtain ⟨ez,e,_,_,inj,full,_,law,read⟩ := real Ω gen
  obtain ⟨r',pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  have h := law.2.1 _ ((image_member_l e inj full).mpr hx) r' pay
  have v := (read _ hx _ pay _ hn _ hk _ m).mp hit
  refine ⟨fun xo i hi => h.1 (congrArg e xo) _ _ v (e i) ((image_member_l e inj full).mpr hi),?_⟩
  intro all
  apply inj
  refine h.2.1 ?_ _ _ v
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (full A y).mp hy
  exact (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp (all a ha)

include onto ord reg alg st hx real in
theoremₛ voter_indicator (xr : Reading_d pairs w T U x r) (nk : ent n k r)
    (yb : M.mem Y B) (yx : ent Y x L) :
    (M.mem Y U → k = n) ∧ (¬ M.mem Y U → ∀ i, ¬ M.mem i k) := by
  have hn := xr.1.1.input_mem_of_pairMember nk
  have hk := xr.1.1.output_mem_of_pairMember nk
  obtain ⟨X,xu,m⟩ := (xr.2 n hn k hk).mp nk
  constructor
  · intro yu
    obtain ⟨Ω,gen,hit,h⟩ := two_hits Z enum onto ord reg st xu yu
    obtain ⟨ez,e,_,_,inj,full,trace,law,read⟩ := real Ω gen
    obtain ⟨r',pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
    have v := (read _ hx _ pay _ hn _ hk _ m).mp hit
    have edge := (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp yx
    exact inj (((law.2.1 _ ((image_member_l e inj full).mpr hx) r' pay).2.2 _ edge _ _ v).1
      ((trace_hit e trace inj full Y).mpr h))
  intro no i hi
  obtain ⟨N,neg⟩ := alg.imp Y z yb alg.bot_mem
  obtain ⟨Ω,gen,hit,⟨p,gp,pn⟩⟩ := two_hits Z enum onto ord reg st xu ((st.2.2.2 _ yb _ neg).mpr no)
  obtain ⟨ez,e,_,_,inj,full,trace,law,read⟩ := real Ω gen
  obtain ⟨r',pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  have v := (read _ hx _ pay _ hn _ hk _ m).mp hit
  have edge := (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp yx
  refine ((law.2.1 _ ((image_member_l e inj full).mpr hx) r' pay).2.2 _ edge _ _ v).2
    (fun h => ?_) _ ((image_member_l e inj full).mpr hi)
  obtain ⟨q,gq,qy⟩ := (trace_hit e trace inj full Y).mp h
  have anti := (ropen_neg_values_l zf ord reg.1 reg.2.2 alg.toBoolean_d reg.2.1 yb neg p).mp pn
  obtain ⟨u,gu,up,uq⟩ := gen.directed _ _ gp gq
  have hu := gen.proper _ gu
  exact anti.2.2 u ⟨hu.1,hu.2,up⟩
    (((reg.1 Y).mp yb).2.1 q u (gen.proper _ gq).1 ⟨hu.1,hu.2,uq⟩ qy)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
