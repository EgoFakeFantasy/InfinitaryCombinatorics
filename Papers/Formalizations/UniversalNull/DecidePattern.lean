import Formalizations.UniversalNull.FiniteDigits
import Formalizations.UniversalNull.FibrePrincipal
import Formalizations.UniversalNull.CopyCounts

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
open Samples.Pricing Samples.Disintegration Birth
variable (ord : Cond_order_d M C S C) (ro : Regular_d M C S A R o)
    (alg : BooleanZF.Cba_d pairs A R o) (voter : State_d pairs A R o U)
    (fe : fin E) (fj : fn j E C)

variable (M : Structure.{u}) in
set_predicate VotePattern_d / votePattern_m (C S j U K) in M :=
  ⟪∀ W ∈ U, ∃ r ∈ C, r ∈ W ∧ ∀ X ∈ K, ∀ p, entry_sat_l(X,p,j) →
    ∀ Y, rpr_sat_l(C,S,C,p,Y) →
      (Y ∈ U → entry_sat_l(r,p,S)) ∧ (Y ∉ U → ¬ cmp_sat_l(C,S,C,r,p))⟫

include ro alg in
theoremₛ common_principal (hu : M.mem u A) (hy : M.mem y A)
    (meet : BooleanZF.Meet_d pairs A R u y o)
    (ru : M.mem r u) (py : Rpr_d C S C p y) : ¬ Cmp_d M C S C r p := by
  rintro ⟨a,ar,ap⟩
  have op := (ro.1 _).mp hu
  have au := op.2.1 _ _ (op.1 _ ru).1 ar ru
  have ay := py.1.2.1 _ _ (py.1.1 _ py.2.1).1 ⟨ar.1,ar.2.1,ap⟩ py.2.1
  exact ro.2.1 a ((ropen_meet_values_l zf ro.1 ro.2.2 alg.toBoolean_d hu hy meet a).mpr ⟨au,ay⟩)

include ord ro alg voter in
theoremₛ choose_side (hp : M.mem p C) :
    ∃ W, M.mem W U ∧ ∀ r, M.mem r W → ∀ Y, Rpr_d C S C p Y →
      (M.mem Y U → Cmp_d M C S C r p) ∧ (¬ M.mem Y U → ¬ Cmp_d M C S C r p) := by
  obtain_dep ⟨f,ff,law⟩ := principal_table Z ord ro
  obtain_dep ⟨Y,hy,py⟩ := ff.2.2 _ hp
  have pr := law _ _ py
  by_cases yes : M.mem Y U
  · refine ⟨Y,yes,?_⟩
    intro r ry X px
    have hr := pr.1.1 _ ry
    exact ⟨fun _ => pr.dense_l zf ord ry _ (below_refl_l ord hr.1 hr.2),
      fun miss => (miss (pr.unique_l zf px ▸ yes)).elim⟩
  obtain_dep ⟨N,neg⟩ := alg.imp _ _ hy alg.bot_mem
  obtain_dep ⟨d,meet⟩ := alg.meet _ _ neg.1 hy
  obtain ⟨dn,dy⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  have eq := alg.toBoolean_d.disjoint_l pairs hy meet.1 neg dy dn
  subst d
  refine ⟨N,(voter.2.2.2 _ hy _ neg).mpr yes,?_⟩
  intro r rn X px
  exact ⟨fun y => (yes (px.unique_l zf pr ▸ y)).elim,
    fun _ => common_principal Z ro alg neg.1 hy meet rn pr⟩

include hw ord ro alg voter fe fj in
theoremₛ decide_pattern : VotePattern_d M C S j U E := by
  obtainₛ P,pow := ⟪𝒫(E)⟫
  obtainₛ H,cut := ⟪K ∈ P | votePattern_sat_l(C,S,j,U,K)⟫
  apply finite_requirements Z hw fe pow cut
  · intro K empty W wu
    obtain_dep ⟨r,hr,rw⟩ := state_point Z ro voter wu
    exact ⟨r,hr,rw,fun _ h => (empty _ h).elim⟩
  intro K i L sub ie ih ins W wu
  obtain_dep ⟨p,hp,ip⟩ := fj.2.2 _ ie
  obtain_dep ⟨B,bu,side⟩ := choose_side Z ord ro alg voter hp
  obtain_dep ⟨D,du,dw,db⟩ := voter.1.2.2.2 _ wu _ bu
  obtain_dep ⟨r,hr,rd,test⟩ := ih _ du
  have rw := ((ro.2.2 _ _).mp dw).2.2 _ rd
  have rb := ((ro.2.2 _ _).mp db).2.2 _ rd
  have out : ∃ s, Below_d M C S C s r ∧ (Cmp_d M C S C r p → ent s p S) := by
    by_cases h : Cmp_d M C S C r p
    · obtain_dep ⟨s,sr,sp⟩ := h
      exact ⟨s,sr,fun _ => sp⟩
    exact ⟨r,below_refl_l ord hr (proper Z hr),fun e => (h e).elim⟩
  obtain_dep ⟨s,sr,go⟩ := out
  have down {u} (no : ¬ Cmp_d M C S C r u) : ¬ Cmp_d M C S C s u := by
    rintro ⟨v,vs,vu⟩
    exact no ⟨v,below_trans_l ord hr vs sr,vu⟩
  refine ⟨s,sr.1,((ro.1 _).mp (voter.1.1 _ wu)).2.1 _ _ hr sr rw,?_⟩
  intro X xl u xu Y uy
  have hu := fj.output_mem_of_pairMember xu
  rcases (ins _).mp xl with h|rfl
  · have old := test X h _ xu _ uy
    exact ⟨fun yes => ord.trans _ _ _ sr.1 hr hu sr.2.2 (old.1 yes),
      fun no => down (old.2 no)⟩
  have eq := fj.1.2 _ _ _ xu ip
  subst u
  have new := side r rb _ uy
  exact ⟨fun yes => go (new.1 yes),fun no => down (new.2 no)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
