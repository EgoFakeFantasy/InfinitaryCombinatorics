import Formalizations.UniversalNull.FiniteRequirements
import Formalizations.UniversalNull.QuotientTrace

/-! Agreement on an internally finite list of old events. Induct with
one extra event a in the hypothesis. Its two pieces allow the next
test to be added without enumerating all truth assignments. -/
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
open Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (M : Structure.{u})
set_predicate Matches_d / matches_m (A E W Y) in M :=
  ⟪∀ x ∈ E, x ∈ A → (x ∈ W ↔ x ∈ Y)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate FiniteAgreement_d / finiteAgreement_m (A R o G U E) in M using K₀ :=
  ⟪∀ a ∈ A, ∃ p ∈ G, ∀ W, state_sat_l(A,R,o,W) → p ∈ W → a ∈ W →
    ∃ Y ∈ U, a ∈ Y ∧ matches_sat_l(A,E,W,Y)⟫

variable {Γ : M.Domain} (hw : M.IsOmega w) (alg : Birth.Algebra_d pairs A R o)
    (base : Base_d M A R o G) (locus : Locus_d pairs A R o U Q)
    (quot : Quotient_d M A R o B L Γ Q) (trace : TraceBase_d M B L Γ G)

include base quot trace in
theoremₛ excludes (ha : M.mem a A) (miss : ¬ M.mem a Q) :
    ∃ p, M.mem p G ∧ ∀ W, State_d pairs A R o W → M.mem p W → ¬ M.mem a W := by
  apply Classical.byContradiction
  intro no
  refine miss ((quot a).mpr ⟨ha,?_,?_⟩)
  · intro e
    obtain ⟨p,hp⟩ := base.2.2.1
    exact no ⟨p,hp,fun W st _ h => st.1.2.1 (e ▸ h)⟩
  intro Y yb y yy hit
  apply Classical.byContradiction
  intro bad
  refine no ⟨y,(trace _).mpr ⟨Y,yb,yy,hit⟩,?_⟩
  intro W st yw aw
  obtain ⟨d,dw,da,dy⟩ := st.1.2.2.2 _ aw _ yw
  exact bad ⟨d,⟨st.1.1 d dw,fun e => st.1.2.1 (e ▸ dw),da⟩,dy⟩

include alg base locus in
theoremₛ agree_insert (ih : FiniteAgreement_d pairs A R o G U E)
    (ins : ∀ x, M.mem x T ↔ M.mem x E ∨ x = i) : FiniteAgreement_d pairs A R o G U T := by
  intro a ha
  by_cases hi : M.mem i A
  · obtain ⟨n,neg⟩ := alg.2.2.2.2.2.2 i hi
    obtain ⟨x,mx⟩ := alg.2.2.2.2.2.1 a ha i hi
    obtain ⟨y,my⟩ := alg.2.2.2.2.2.1 a ha n neg.1
    obtain ⟨p,hp,left⟩ := ih x mx.1
    obtain ⟨q,hq,right⟩ := ih y my.1
    obtain ⟨d,hd,dp,dq⟩ := base.2.2.2 p hp q hq
    refine ⟨d,hd,?_⟩
    intro W st dw aw
    by_cases iw : M.mem i W
    · obtain ⟨Y,yu,xy,ok⟩ := left W st (st.2.1 d dw p (base.1 _ hp) dp)
        ((st.2.2.1 _ ha _ hi _ mx).mpr ⟨aw,iw⟩)
      obtain ⟨ay,iy⟩ := ((locus.1 _ yu).2.2.1 _ ha _ hi _ mx).mp xy
      refine ⟨Y,yu,ay,?_⟩
      intro v hv va
      rcases (ins v).mp hv with ve|rfl
      · exact ok v ve va
      exact iff_of_true iw iy
    obtain ⟨Y,yu,yy,ok⟩ := right W st (st.2.1 d dw q (base.1 _ hq) dq)
      ((st.2.2.1 _ ha _ neg.1 _ my).mpr ⟨aw,(st.2.2.2 _ hi _ neg).mpr iw⟩)
    obtain ⟨ay,ny⟩ := ((locus.1 _ yu).2.2.1 _ ha _ neg.1 _ my).mp yy
    have iy := ((locus.1 _ yu).2.2.2 _ hi _ neg).mp ny
    refine ⟨Y,yu,ay,?_⟩
    intro v hv va
    rcases (ins v).mp hv with ve|rfl
    · exact ok v ve va
    exact iff_of_false iw iy
  obtain ⟨d,hd,test⟩ := ih a ha
  refine ⟨d,hd,?_⟩
  intro W st dw aw
  obtain ⟨Y,yu,ay,ok⟩ := test W st dw aw
  exact ⟨Y,yu,ay,fun v hv va => ok v ((ins v).mp hv |>.resolve_right (fun e => hi (e ▸ va))) va⟩

include hw alg base locus quot trace in
theoremₛ finite_agreement (fe : fin E) :
    ∃ p, M.mem p G ∧ ∀ W, State_d pairs A R o W → M.mem p W →
      ∃ Y, M.mem Y U ∧ Matches_d M A E W Y := by
  obtainₛ P,pow := ⟪𝒫(E)⟫
  obtainₛ H,cut := ⟪K ∈ P | finiteAgreement_sat_l(A,R,o,G,U,K)⟫ using pairs
  have all : FiniteAgreement_d pairs A R o G U E := by
    apply finite_requirements Z hw fe pow cut
    · intro K empty a ha
      by_cases aq : M.mem a Q
      · obtain ⟨Y,yu,ay⟩ := (locus.2 a).mp aq
        obtain ⟨p,hp⟩ := base.2.2.1
        exact ⟨p,hp,fun _ _ _ _ => ⟨Y,yu,ay,fun x h => (empty x h).elim⟩⟩
      obtain ⟨p,hp,miss⟩ := excludes Z base quot trace ha aq
      exact ⟨p,hp,fun W st pw aw => (miss W st pw aw).elim⟩
    exact fun _ _ _ _ _ ih ins => agree_insert Z alg base locus ih ins
  obtain ⟨t,tt⟩ := alg.2.2.2.2.2.2 o alg.2.2.2.1
  obtain ⟨p,hp,ready⟩ := all t tt.1
  refine ⟨p,hp,?_⟩
  intro W st pw
  obtain ⟨Y,yu,_,ok⟩ := ready W st pw ((st.2.2.2 _ alg.2.2.2.1 _ tt).mpr st.1.2.1)
  exact ⟨Y,yu,ok⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
