import Formalizations.UniversalNull.AntichainSums
import Formalizations.UniversalNull.FiniteRequirements

/-! Pass from finitely many conditions in the antichain union to
one member of E, by internal finite induction. -/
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
open Birth
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (reg : Forest.Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z)
    (eb : M.MemberSubset E B)
    (closed : ∀ X, M.mem X E → ∀ Y, M.mem Y E → BooleanZF.Meet_d pairs B S X Y z →
      ∀ T, BooleanZF.Join_d pairs B S X Y T → M.mem T E)
    (ant : YesMetaZFC.Model.Forcing.Internal.Antichain_d M B S z I)
    (ie : M.MemberSubset I E)

include hw reg alg eb closed ant ie in
theoremₛ pack_finite (ne : ∃ a, M.mem a I) (fl : fin L)
    (old : ∀ T, M.mem T L → ∃ a, M.mem a I ∧ M.mem T a) :
    ∃ X, M.mem X E ∧ M.MemberSubset L X := by
  obtainₛ U,pow := ⟪𝒫(L)⟫
  obtainₛ H,cut := ⟪K ∈ U | ∃ X ∈ E, packed_sat_l(B,S,z,I,X) ∧ K ⊆ X⟫ using pairs
  let good K := ∃ X, M.mem X E ∧ Packed_d pairs B S z I X ∧ M.MemberSubset K X
  suffices good L by
    obtain ⟨X,xe,_,lx⟩ := this
    exact ⟨X,xe,lx⟩
  apply Forest.finite_requirements Z hw fl pow (good := good) cut
  · intro K empty
    obtain ⟨a,ai⟩ := ne
    exact ⟨a,ie _ ai,fun _ _ h => ⟨a,ai,h,alg.order.refl _ (ant.1 _ ai).1⟩,
      fun t h => (empty t h).elim⟩
  rintro K i N _ il ⟨X,xe,ok,kx⟩ ins
  obtain ⟨a,ai,ia⟩ := old _ il
  obtain ⟨Y,ye,pack,xy,ay⟩ := pack_add Z hw alg eb closed ant ie xe ok ai
  refine ⟨Y,ye,pack,?_⟩
  intro t tn
  rcases (ins t).mp tn with tk|rfl
  · exact ((reg.2.2 _ _).mp xy).2.2 _ (kx t tk)
  exact ((reg.2.2 _ _).mp ay).2.2 _ ia

include hw alg in
theoremₛ remainder (wb : M.mem W B) (xb : M.mem X B) (xw : ent X W S) :
    ∃ Y, M.mem Y B ∧ BooleanZF.Meet_d pairs B S X Y z ∧ BooleanZF.Join_d pairs B S X Y W := by
  obtain ⟨c,neg⟩ := alg.imp _ _ xb alg.bot_mem
  obtain ⟨Y,m⟩ := alg.meet _ _ wb neg.1
  have l : BooleanZF.Meet_d pairs B S W X X :=
    ⟨xb,fun T ht => ⟨fun tx => ⟨alg.order.trans _ _ _ ht xb wb tx xw,tx⟩,And.right⟩⟩
  exact ⟨Y,m.1,divide_event Z hw alg.toBoolean_d wb xb neg l m⟩

include alg in
theoremₛ cover_le (wb : M.mem W B) (ab : M.mem a B)
    (upper : ∀ c, M.mem c I → ent c a S)
    (pred : ∀ q, Below_d M B S z q W → ∃ c, M.mem c I ∧ Cmp_d M B S z q c)
    (ib : M.MemberSubset I B) : ent W a S := by
  obtain ⟨b,neg⟩ := alg.imp _ _ ab alg.bot_mem
  obtain ⟨d,m⟩ := alg.meet _ _ wb neg.1
  apply (alg.toBoolean_d.neg_test_l pairs wb ab neg m).mpr
  apply Classical.byContradiction
  intro nz
  obtain ⟨dw,db⟩ := BooleanZF.meet_bounds_d pairs alg.order m
  obtain ⟨c,ci,r,⟨rb,rn,rd⟩,rc⟩ := pred _ ⟨m.1,nz,dw⟩
  exact rn (alg.toBoolean_d.disjoint_l pairs ab rb neg
    (alg.order.trans _ _ _ rb (ib _ ci) ab rc (upper _ ci))
    (alg.order.trans _ _ _ rb m.1 neg.1 rd db))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
