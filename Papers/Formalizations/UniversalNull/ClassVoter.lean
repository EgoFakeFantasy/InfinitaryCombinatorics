import Formalizations.UniversalNull.FiniteAgreement
import Formalizations.UniversalNull.SampleCopies
import Formalizations.UniversalNull.ClassOperations
import Formalizations.UniversalNull.SlicePartition

/-! Every voter in the locus extends to the full completion. For a
finite list of representatives one can realize its votes with arbitrarily
many labelled copies, so multiplicities of finite trials are retained. -/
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
open Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable {Γ : M.Domain} (hw : M.IsOmega w) (alg : Birth.Algebra_d pairs A R o)
    (base : Base_d M A R o G) (locus : Locus_d pairs A R o U Q)
    (quot : Quotient_d M A R o B L Γ Q) (trace : TraceBase_d M B L Γ G)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (big : BooleanZF.Cba_d pairs C S z) (ff : fn f A C)
    (graph : ∀ x X, ent x X f ↔ M.mem x A ∧ Class_d M U Q x X)
    (pan : Panel_d pairs A R o J F) (all : Copies_d pairs w C S z K P)

include hw alg locus res reg big ff graph in
theoremₛ extend_voter (yu : M.mem Y U) :
    ∃ T, State_d pairs C S z T ∧ ∀ x X, ent x X f → (M.mem x Y ↔ M.mem X T) := by
  have sy := locus.1 Y yu
  have sub : M.MemberSubset Y Q := fun x h => (locus.2 x).mpr ⟨Y,yu,h⟩
  obtain ⟨T,st,keep⟩ := extend_directed Z hw res reg big sy.1 sub
  have lift a E (ae : ent a E f) (ay : M.mem a Y) : M.mem E T :=
    keep a ay E (ff.output_mem_of_pairMember ae)
      ((((graph _ _).mp ae).2 a).mpr ⟨sub _ ay,fun _ _ h => h⟩)
  refine ⟨T,st,fun x X xx => ⟨lift _ _ xx,?_⟩⟩
  intro xt
  apply Classical.byContradiction
  intro no
  have hx := ff.input_mem_of_pairMember xx
  obtain ⟨n,neg⟩ := alg.2.2.2.2.2.2 x hx
  obtain ⟨N,nc,nn⟩ := ff.2.2 n neg.1
  have nt := lift _ _ nn ((sy.2.2.2 _ hx _ neg).mpr no)
  obtain ⟨d,m⟩ := alg.2.2.2.2.2.1 n neg.1 x hx
  have dz := (neg.adjoint_l pairs (Birth.order Z alg) neg.1 m).mp (alg.1 n neg.1)
  have eq := alg.2.2.1 d m.1 o alg.2.2.2.1 dz (alg.2.2.2.2.1 _ m.1)
  subst d
  have xc := ff.output_mem_of_pairMember xx
  have dis := class_disjoint Z locus reg big neg.1 hx m nc xc
    ((graph _ _).mp nn).2 ((graph _ _).mp xx).2
  exact st.1.2.1 ((st.2.2.1 _ nc _ xc _ dis).mpr ⟨nt,xt⟩)

section
variable (M : Structure.{u})
set_predicate Simulates_d / simulates_m (E f F P j k) in M :=
  ⟪∀ x ∈ E, ∀ X, entry_sat_l(x,X,f) → (vote_sat_l(F,x,j) ↔ vote_sat_l(P,X,k))⟫

set_predicate LabelCopy_d / labelCopy_m (k j E f F P h) bound in M :=
  ⟪simulates_sat_l(E,f,F,P,j,k) ∧ ∃ i T, entry_sat_l(j,i,h) ∧ kpair_sat_l(k,i,T)⟫
end

include hw alg locus res reg big ff graph pan all in
theoremₛ choose_copy (hi : M.mem i w) (ji : ent j i h)
    (ju : ent j W F) (yu : M.mem Y U) (match' : Matches_d M A E W Y) :
    ∃ k, M.mem k K ∧ LabelCopy_d M k j E f F P h := by
  obtain ⟨T,st,ok⟩ := extend_voter Z hw alg locus res reg big ff graph yu
  obtain ⟨k,key⟩ := (pairs).total i T
  obtain ⟨hk,kt⟩ := all.2 i hi T st k key
  refine ⟨k,hk,?_,i,T,ji,key⟩
  intro x xe X xx
  rw [vote_at Z pan ju,vote_at Z all.1 kt]
  exact (match' x xe (ff.input_mem_of_pairMember xx)).trans (ok _ _ xx)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
