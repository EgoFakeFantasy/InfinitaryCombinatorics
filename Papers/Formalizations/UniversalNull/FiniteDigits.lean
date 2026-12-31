import Formalizations.UniversalNull.PayoffTable
import Formalizations.UniversalNull.FiniteRequirements

/-! Arbitrary ultrafilters on the completion must decide each finite
mesh. This uses internal finite intersection, not genericity of a voter. -/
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

variable (M : Structure.{u}) in
set_predicate Avoids_d / avoids_m (T x n U E) in M :=
  ⟪∃ W ∈ U, ∀ k ∈ E, ∀ Y, mark_sat_l(T,x,n,k,Y) → ∀ p ∈ W, p ∉ Y⟫

variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U) (hx : M.mem x A)

include reg st in
theoremₛ state_point (wu : M.mem W U) : ∃ p, M.mem p D ∧ M.mem p W := by
  apply Classical.byContradiction
  intro no
  apply st.1.2.1
  have e := Z.1.eq_of_same_members W z fun p =>
    ⟨fun h => (no ⟨p,(((reg.1 _).mp (st.1.1 _ wu)).1 p h).1,h⟩).elim,fun h => (reg.2.1 p h).elim⟩
  exact e ▸ wu

include hw reg alg tab st hx in
theoremₛ avoid_digits (hn : M.mem n w) (fe : fin E) (ew : M.MemberSubset E w)
    (miss : ∀ k, M.mem k E → ∀ Y, Mark_d M T x n k Y → ¬ M.mem Y U) :
    Avoids_d M T x n U E := by
  obtainₛ P,pow := ⟪𝒫(E)⟫
  obtainₛ H,cut := ⟪K ∈ P | avoids_sat_l(T,x,n,U,K)⟫
  apply finite_requirements Z hw fe pow cut
  · intro K empty
    obtain ⟨W,wu⟩ := st.1.2.2.1
    exact ⟨W,wu,fun k hk => (empty k hk).elim⟩
  rintro K i L _ ie ⟨W,wu,keep⟩ ins
  obtain ⟨Y,yb,m,eq⟩ := tab x hx n hn i (ew i ie)
  obtain ⟨N,neg⟩ := alg.imp Y z yb alg.bot_mem
  have nu := (st.2.2.2 Y yb N neg).mpr (miss i ie Y m)
  obtain ⟨C,cu,cw,cn⟩ := st.1.2.2.2 _ wu _ nu
  refine ⟨C,cu,?_⟩
  intro k kl X mark p pc
  rcases (ins k).mp kl with h|rfl
  · exact keep k h X mark p (((reg.2.2 C W).mp cw).2.2 p pc)
  have ex := eq _ mark
  subst X
  intro py
  obtain ⟨v,meet⟩ := alg.meet Y N yb neg.1
  obtain ⟨vy,vn⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  have vz := alg.toBoolean_d.disjoint_l pairs yb meet.1 neg vy vn
  have pv := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d yb neg.1 meet p).mpr
    ⟨py,((reg.2.2 C N).mp cn).2.2 p pc⟩
  exact reg.2.1 p (vz ▸ pv)

include hw reg alg tab st hx in
theoremₛ decide_digit (hn : M.mem n w)
    (cover : ∀ p, M.mem p D → ∃ k Y q, (M.mem k n ∨ k = n) ∧ Mark_d M T x n k Y ∧
      Below_d M D V D q p ∧ M.mem q Y) :
    ∃ k, (M.mem k n ∨ k = n) ∧ ∃ Y, M.mem Y U ∧ Mark_d M T x n k Y := by
  obtain ⟨s,suc,hs⟩ := hw.1.2 n hn
  apply Classical.byContradiction
  intro no
  have le k (h : M.mem k s) := ((suc k).mp h).imp_right (Z.1.eq_of_same_members k n)
  obtain ⟨W,wu,avoid⟩ := avoid_digits Z hw reg alg tab st hx hn
    (show fin s from ⟨s,hs,CantorMass.refl Z _⟩) ((hw.isOrdinal kp).transitive _ hs)
    (fun k h Y m yu => no ⟨k,le k h,Y,yu,m⟩)
  obtain ⟨p,hp,pw⟩ := state_point Z reg st wu
  obtain ⟨k,Y,q,kn,m,b,hit⟩ := cover p hp
  have ks : M.mem k s := by
    rcases kn with l|rfl
    · exact (suc _).mpr (.inl l)
    exact suc.predecessor_mem
  exact avoid k ks Y m q ((((reg.1 W).mp (st.1.1 _ wu)).2.1 p q hp b pw)) hit

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
