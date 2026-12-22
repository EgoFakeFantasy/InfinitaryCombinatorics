import Formalizations.UniversalNull.LiftProbability
import Formalizations.UniversalNull.QuotientPanel

/-! An old Boolean event x determines a regular open of the quotient Q.
Here U is any family of ultrafilters with union Q, so this also applies
when the extension only supplies a separating subfamily. -/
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

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Locus_d / locus_m (A R o U Q) in M using K₀ :=
  ⟪(∀ W ∈ U, state_sat_l(A,R,o,W)) ∧ ∀ q, q ∈ Q ↔ ∃ W ∈ U, q ∈ W⟫

variable (M : Structure.{u}) in
set_predicate Class_d / class_m (U Q x X) in M :=
  ⟪∀ q, q ∈ X ↔ q ∈ Q ∧ ∀ W ∈ U, q ∈ W → x ∈ W⟫

variable (base : Algebra_d pairs A R o) (locus : Locus_d pairs A R o U Q)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (alg : BooleanZF.Cba_d pairs C S z)

include base locus res in
theoremₛ class_open (hx : M.mem x A) (cl : Class_d M U Q x X) :
    Ropen_d Q V Q X := by
  refine ⟨fun p hp => ⟨((cl p).mp hp).1,Insertion.proper Z ((cl p).mp hp).1⟩,?_,?_⟩
  · intro p q _ qp hp
    obtain ⟨pq,all⟩ := (cl p).mp hp
    obtain ⟨W,wu,pw⟩ := (locus.2 p).mp pq
    have pa := (locus.1 W wu).1.1 p pw
    exact (cl q).mpr ⟨qp.1,fun Y yu qy => all Y yu
      ((locus.1 Y yu).2.1 q qy p pa ((res q p).mp qp.2.2).2.2)⟩
  intro p hp _ dense
  refine (cl p).mpr ⟨hp,?_⟩
  intro W wu pw
  have st := locus.1 W wu
  apply Classical.byContradiction
  intro no
  obtain ⟨n,neg⟩ := base.2.2.2.2.2.2 x hx
  obtain ⟨q,qw,qp,qn⟩ := st.1.2.2.2 p pw n ((st.2.2.2 x hx n neg).mpr no)
  have hq := (locus.2 q).mpr ⟨W,wu,qw⟩
  obtain ⟨d,dq,dx⟩ := dense q ⟨hq,Insertion.proper Z hq,(res q p).mpr ⟨hq,hp,qp⟩⟩
  obtain ⟨Y,yu,dy⟩ := (locus.2 d).mp dq.1
  have sy := locus.1 Y yu
  have qy := sy.2.1 d dy q (st.1.1 q qw) ((res d q).mp dq.2.2).2.2
  exact ((sy.2.2.2 x hx n neg).mp (sy.2.1 q qy n neg.1 qn)) (((cl d).mp dx).2 Y yu dy)

include base locus res reg in
theoremₛ class_map : ∃ f, fn f A C ∧ ∀ x X, ent x X f ↔ M.mem x A ∧ Class_d M U Q x X := by
  obtainₛ f,ff,read := ⟪x ∈ A ↦ X ∈ C | class_sat_l(U,Q,x,X)⟫ using pairs
  case total =>
    intro x _
    obtainₛ X,cut := ⟪q ∈ Q | ∀ W ∈ U, q ∈ W → x ∈ W⟫
    exact ⟨X,cut⟩
  case unique =>
    exact fun _ _ X Y h k => Z.1.eq_of_same_members X Y fun q => (h q).trans (k q).symm
  case bound =>
    exact fun _ _ hx cl => (reg.1 _).mpr (class_open Z base locus res hx cl)
  exact ⟨f,ff,read⟩

include locus reg in
theoremₛ class_zero (cl : Class_d M U Q o X) : X = z := by
  apply Z.1.eq_of_same_members
  intro q
  refine ⟨fun h => ?_,fun h => (reg.2.1 q h).elim⟩
  obtain ⟨hq,all⟩ := (cl q).mp h
  obtain ⟨W,wu,qw⟩ := (locus.2 q).mp hq
  exact ((locus.1 W wu).1.2.1 (all W wu qw)).elim

include reg in
theoremₛ class_positive (cl : Class_d M U Q x X) (hx : M.mem x Q) : X ≠ z := by
  intro eq
  exact reg.2.1 x (eq ▸ (cl x).mpr ⟨hx,fun _ _ h => h⟩)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
