import Formalizations.UniversalNull.FiniteAntichain

/-! The remainder of a finite subcover is small in the completed
measure algebra. Almost inclusion is used on both sides. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)

include hw random reg alg in
theoremₛ disjoint_measure (xb : M.mem X B) (yb : M.mem Y B)
    (dis : BooleanZF.Meet_d pairs B S X Y z)
    (ax : M.mem A X) (ry : M.mem R Y) (out : ∀ x, M.mem x C ↔ M.mem x P ∧ ¬ M.mem x R) :
    Almost_d pairs w P A C := by
  have inc := random.2.1.2.2.2.1
  have ox := (reg.1 X).mp xb
  have oy := (reg.1 Y).mp yb
  have ad := (ox.1 A ax).1
  have rd := (oy.1 R ry).1
  have ma := ((random.1 A).mp ad).1
  obtainₛ T,both := ⟪x ∈ A | x ∈ R⟫
  have diff x : M.mem x T ↔ M.mem x A ∧ ¬ M.mem x C := by
    apply (both x).trans
    exact and_congr_right fun xa => ⟨fun h xc => ((out x).mp xc).2 h,fun h =>
      Classical.byContradiction (fun n => h ((out x).mpr ⟨ma.1 _ xa,n⟩))⟩
  apply (almost_null Z ma.1 diff).mpr
  apply Classical.byContradiction
  intro nz
  have td := random.2.1.2.2.2.2 _ ad _ rd T both nz
  have sub {a} (ha : M.mem a D) (ta : M.MemberSubset T a) : Below_d M D V D T a :=
    ⟨td,Insertion.proper Z td,(inc T td a ha).mpr ta⟩
  exact reg.2.1 T ((ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d xb yb dis T).mpr
    ⟨ox.2.1 A T ad (sub ad (fun _ h => ((both _).mp h).1)) ax,
      oy.2.1 R T rd (sub rd (fun _ h => ((both _).mp h).2)) ry⟩)

include hw random reg alg in
theoremₛ residual_bound (xb : M.mem X B) (yb : M.mem Y B)
    (dis : BooleanZF.Meet_d pairs B S X Y z)
    (ry : M.mem R Y) (ra : Almost_d pairs w P R A)
    (fl : fin L) (lx : M.MemberSubset L X) (err : Error_d pairs w P k U)
    (hit : ∀ x, M.mem x A → ¬ M.mem x U → ∃ T, M.mem T L ∧ M.mem x T) :
    Bound_d pairs w P k R := by
  obtainₛ C,out := ⟪x ∈ P | x ∉ R⟫
  obtainₛ T,un := ⟪⋃L⟫
  have py := random.2.1.1
  have sub Q h := ((random.1 Q).mp (((reg.1 _).mp xb).1 _ (lx Q h)).1).1.1
  obtain ⟨n,hn,count⟩ := fl
  have le := almost_union Z hw py (trans Z count
    (inc Z ((hw.isOrdinal kp).transitive.memberSubset hn))) sub un
    (fun Q h => disjoint_measure Z hw random reg alg xb yb dis (lx Q h) ry out)
  intro i hi
  obtain ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain ⟨E,ee,miss⟩ := ra j hj
  obtain ⟨H,eh,other⟩ := le j hj
  obtain ⟨G,eg,union⟩ := error_add Z hw py hj sj.predecessor_mem ee eh
  refine ⟨G,U,eg,err,?_⟩
  intro x xr xg
  have xa := Classical.byContradiction (fun no => xg ((union _).mpr (.inl (miss x xr no))))
  exact Classical.byContradiction fun xu => xg ((union _).mpr (.inr
    (other x ((un x).mpr (hit _ xa xu)) (fun xc => ((out x).mp xc).2 xr))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
