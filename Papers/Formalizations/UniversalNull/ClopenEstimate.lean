import Formalizations.UniversalNull.WordRatios
import Formalizations.UniversalNull.MissingWords

/-! An estimate from a possibly different decision level. Only
the excess of the test set over X needs to be small. -/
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

variable (hw : M.IsOmega w) (py : pow P w)

include hw py in
theoremₛ word_upper (hn : M.mem n w) (dec : Decided_d M P X n)
    (a : Words_d M n X A) (pw : pow W n) (fa : fin A) (fw : fin W)
    (hk : M.mem k w) (cp : M.MemberSubset C P) (dc : Decided_d M P C k)
    (b : Words_d M k C B) (pv : pow V k) (fb : fin B) (fv : fin V)
    (i p d : Mesh Z hw) (lower : i*size Z hw fv ≤ p*size Z hw fb)
    (diff : ∀ x, M.mem x E ↔ M.mem x C ∧ ¬ M.mem x X)
    (tiny : Tiny_d pairs w d.val E) :
    i*size Z hw fw*d ≤ p*size Z hw fa*d + p*size Z hw fw := by
  obtain ⟨m,hm,nm,km⟩ := join_nat Z hw hn hk
  obtainₛ U,pu := ⟪𝒫(m)⟫
  obtain ⟨L,wl⟩ := words Z m X
  obtain ⟨J,wj⟩ := words Z m C
  obtain ⟨I,wi⟩ := words Z m E
  have fu := small_words Z hw hm pu
  have fl := words_finite Z hw hm wl
  have fj := words_finite Z hw hm wj
  have fi := words_finite Z hw hm wi
  have up := level_ratio Z hw py hn hm nm dec a wl pw pu fa fl fw fu
  have back := level_ratio Z hw py hk hm km dc b wj pv pu fb fj fv fu
  have hu := cube_positive Z hw pu fu
  have lv := (level_le Z (cube_positive Z hw pv fv) hu back i p 0).mp (by
    rw [zero_mul,add_zero]
    exact lower)
  rw [zero_mul,add_zero] at lv
  have de : Decided_d M P E m := by
    intro x xe y yp xy
    obtain ⟨xc,no⟩ := (diff x).mp xe
    have xp := cp x xc
    exact (diff y).mpr ⟨dc _ xc _ yp (trim km xy),
      fun yx => no (dec _ yx _ xp (CantorMass.flip (trim nm xy)))⟩
  have small := level_tiny Z hw py hm de wi pu fi fu d tiny
  obtainₛ H,h := ⟪x ∈ J | x ∈ L⟫
  have fh := ZF.finite_subset_l pairs zf fj (Y := H) (fun _ e => ((h _).mp e).1)
  have split := split_count Z (hw := hw) fj fh (fun _ e => ((h _).mp e).1) fi (by
    intro x
    rw [wi x,wj x,h x,wj x,wl x,diff x]
    exact ⟨fun e => ⟨⟨e.1.1,e.2⟩,fun t => e.1.2 t.2.1⟩,
      fun e => ⟨⟨e.1.1,fun t => e.2 ⟨e.1,t,e.1.2⟩⟩,e.1.2⟩⟩)
  have hl := (size_le (Z := Z) (hw := hw) fh fl).mpr (inc Z fun x e => ((h x).mp e).2)
  rw [mul_right_comm i,mul_right_comm p]
  apply (level_le Z (cube_positive Z hw pw fw) hu up (i*d) (p*d) p).mpr
  calc
    _ = i*size Z hw fu*d := mul_right_comm _ _ _
    _ ≤ p*size Z hw fj*d := mul_le_mul_of_nonneg_right lv d.nonneg
    _ = p*d*size Z hw fh + p*(d*size Z hw fi) := by
      rw [mul_right_comm p,split,mul_add,mul_assoc p d (size Z hw fi)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl (nonneg _))
      (mul_le_mul_of_nonneg_left small p.nonneg)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
