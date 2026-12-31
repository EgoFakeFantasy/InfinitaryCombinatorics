import Formalizations.UniversalNull.QuotientTrace
import Formalizations.UniversalNull.OccurrenceName
import Formalizations.UniversalNull.PayoffLaw

/-! The images of old events hit by the generic form a directed base.
Every ultrafilter extending this base has the specified restriction. -/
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

include Z in
theoremₛ trace_exists (ff : fn L B A) (Γ : M.Domain) :
    ∃ H, TraceBase_d M B L Γ H := by
  obtainₛ H,cut := ⟪y ∈ A | ∃ Y ∈ B, entry_sat_l(Y,y,L) ∧ ∃ p ∈ Γ, p ∈ Y⟫
  exact ⟨H,fun y => (cut y).trans ⟨And.right,fun h =>
    ⟨ff.output_mem_of_pairMember h.choose_spec.2.1,h⟩⟩⟩

variable (ord : Cond_order_d M D V D) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y Y' y, ent Y y L → ent Y' y L → Y = Y')
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    {Γ H' Q' : N₁.Domain} (trace : ∀ v, N₁.mem v Γ ↔ ∃ p, Ω p ∧ e p = v)
    (cut : TraceBase_d N₁ (e B) (e L) Γ H')
local_alias "target" => kpair_interpretation_l N₁ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj full
open YesMetaZFC.SetTheory.Internal

include Z Z' inj full trace cut in
theoremₛ trace_read (v : N₁.Domain) :
    N₁.mem v H' ↔ ∃ Y y, M.mem Y B ∧ ent Y y L ∧ (∃ p, Ω p ∧ M.mem p Y) ∧ e y = v := by
  rw [cut v]
  constructor
  · rintro ⟨u,ub,uv,hit⟩
    obtain ⟨Y,y,rel,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full uv
    exact ⟨Y,y,mem.mp ub,rel,(trace_hit e trace inj full Y).mp hit,rfl⟩
  rintro ⟨Y,y,yb,rel,hit,rfl⟩
  exact ⟨e Y,mem.mpr yb,(edge Y y L).mp rel,(trace_hit e trace inj full Y).mpr hit⟩

include ord reg alg big emb mono Z' inj full gen trace cut in
theoremₛ trace_good : Base_d N₁ (e A) (e R) (e o) H' := by
  have read := trace_read Z Z' e inj full trace cut
  have f := emb.function
  have gb := generic_completion Z ord reg gen
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨Y,y,_,yy,_,rfl⟩ := (read _).mp hv
    exact mem.mpr (f.output_mem_of_pairMember yy)
  · intro hz
    obtain ⟨Y,y,_,yy,hit,eq⟩ := (read _).mp hz
    have yo := inj eq
    subst y
    obtain ⟨p,_,py⟩ := hit
    exact reg.2.1 _ (mono _ _ _ yy emb.zero ▸ py)
  · obtain ⟨Y,yb,hit⟩ := gb.inhabited
    obtain ⟨y,_,yy⟩ := f.2.2 _ yb
    exact ⟨e y,(read _).mpr ⟨Y,y,yb,yy,hit,rfl⟩⟩
  intro v hv u hu
  obtain ⟨Y,y,yb,yy,hit,rfl⟩ := (read _).mp hv
  obtain ⟨X,x,xb,xx,hit',rfl⟩ := (read _).mp hu
  obtain ⟨W,⟨wb,yes⟩,wy,wx⟩ := gb.directed Y X ⟨yb,hit⟩ ⟨xb,hit'⟩
  obtain ⟨d,_,wd⟩ := f.2.2 _ wb
  have lift {a b c d} (ac : ent a c L) (bd : ent b d L) :=
    emb.toBh_d.mono_l pairs alg.toBoolean_d big.toBoolean_d ac bd
  exact ⟨e d,(read _).mpr ⟨W,d,wb,wd,yes,rfl⟩,
    (edge _ _ _).mp (lift wd yy wy),(edge _ _ _).mp (lift wd xx wx)⟩

include ord reg alg big emb inj full gen trace cut in
theoremₛ trace_extends {W : N₁.Domain} (st : State_d target (e A) (e R) (e o) W)
    (sub : N₁.MemberSubset H' W) (u v : N₁.Domain) (uv : Entry_d N₁ u v (e L)) :
    N₁.mem v W ↔ ∃ q, N₁.mem q Γ ∧ N₁.mem q u := by
  obtain ⟨Y,y,yy,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full uv
  have yb := emb.function.input_mem_of_pairMember yy
  have ya := emb.function.output_mem_of_pairMember yy
  refine ⟨?_,fun hit => sub _ ((cut _).mpr ⟨e Y,mem.mpr yb,(edge _ _ _).mp yy,hit⟩)⟩
  intro yw
  apply (trace_hit e trace inj full Y).mpr
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,neg⟩ := alg.imp Y z yb alg.bot_mem
  obtain ⟨x,_,xx⟩ := emb.function.2.2 _ neg.1
  have hit := (ropen_hit_neg_l zf ord reg.1 reg.2.2 gen alg.toBoolean_d reg.2.1 yb neg).mpr miss
  have xw := sub _ ((trace_read Z Z' e inj full trace cut _).mpr ⟨X,x,neg.1,xx,hit,rfl⟩)
  exact ((st.2.2.2 _ (mem.mpr ya) _
    (checked_imp Z Z' e inj full big ya (emb.neg _ _ _ _ yy xx neg))).mp xw) yw

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
