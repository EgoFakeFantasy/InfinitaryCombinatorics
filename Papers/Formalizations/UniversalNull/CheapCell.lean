import Formalizations.UniversalNull.FairProbability
import Formalizations.UniversalNull.EventAccuracy

/-! A low digit at five times the size of the test cube gives the required bound at all finer clopen levels. -/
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
open RandomInput Samples Samples.Mesh Samples.Disintegration Birth
variable (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (data : CellPrice_d pairs w P D B S z g)

def testScale (hw : M.IsOmega w) (ft : fin T) : Mesh Z hw :=
  ((1+1)+(1+1)+1) * size Z hw ft

include hw in
theoremₛ cheap_cell (fair : Fair_d pairs w P D B S z g)
    (cl : Clopen_d M w P X) (xa : Represents_d pairs w P D X a)
    (ar : ent a r g) (pt : pow T j) (ft : fin T)
    (low : digit (fair.1.2.1 _ _ ar).1 (testScale Z hw ft) ≤ (1+1)+(1+1)) :
    Tiny_d pairs w j X := by
  obtain_dep ⟨xp,k,hk,dec⟩ := cl
  refine ⟨T,pt,k,hk,?_⟩
  intro n hn kn W A pw wa
  have dn : Decided_d M P X n := fun _ hx _ hp e => dec _ hx _ hp (trim kn e)
  have fw := small_words Z hw hn pw
  have fa := words_finite Z hw hn wa
  have aw : M.MemberSubset A W := fun x h => (pw _).mpr ((wa x).mp h).2
  let m := testScale Z hw ft
  let d := digit (fair.1.2.1 _ _ ar).1 m
  have upper := ((within_iff m d fw fa aw).mp
    (fair.2.2 _ _ _ ar xp xa _ hn dn _ _ wa pw _ _ (digit_entry _ m))).2.2
  obtainₛ J,ta := ⟪T × A⟫ using pairs
  have fj := ZF.finite_product_l pairs zf hw ft fa ta
  refine ⟨J,ta,(size_le (Z := Z) (hw := hw) fj fw).mp ?_⟩
  rw [size_mul ft fa ta fj]
  let l : Mesh Z hw := (1+1)+(1+1)
  have pos : 0 < l+1 := lt_of_le_of_lt l.nonneg (grows l Mesh.one_pos)
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc]
  exact le_trans upper (mul_le_mul_of_nonneg_right (add_le_add_left low _) (Mesh.nonneg _))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
