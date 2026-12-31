import Formalizations.UniversalNull.ComplementBound
import Formalizations.UniversalNull.ClopenUpper

/-! The price on the full random algebra agrees exactly with
fair-coin mass on every internally clopen set. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Fair_d / fair_m (w P D B S z g) in M using K₀ :=
  ⟪probability_sat_l(w,B,S,z,g) ∧ exhaustive_sat_l(w,B,S,z,g) ∧
    ∀ a X r, entry_sat_l(a,r,g) → X ⊆ P → RandomInput.represents_sat_l(w,P,D,X,a) →
    ∀ n ∈ w, CantorMass.decided_sat_l(P,X,n) →
    ∀ A W, CantorMass.words_sat_l(n,X,A) → Formula.satisfies_isPowerSet_iff(W,n) →
    ∀ p i, entry_sat_l(p,i,r) → band_sat_l(p,i,W,A)⟫

set_predicate FairProbability_d / fairProbability_m () bound in M using K₀ :=
  ⟪∀ w P D V B S z, Formula.satisfies_isOmega_iff(w) → full_sat_l(w,P,D,V) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    ∃ g, cellPrice_sat_l(w,P,D,B,S,z,g) ∧ Fair_d(w,P,D,B,S,z,g)⟫
end

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)

include hw random reg alg in
theoremₛ fair_of_cell (data : CellPrice_d pairs w P D B S z g) :
    Fair_d pairs w P D B S z g := by
  refine ⟨data.1,data.2.1,?_⟩
  intro a X r ar xp rep n hn dec A W wa pw p i pi
  have py := random.2.1.1
  obtain ⟨_,_,ff⟩ := data.1.1
  have ha := ff.input_mem_of_pairMember ar
  have cl : Clopen_d M w P X := ⟨xp,n,hn,dec⟩
  have mx := meas_open Z hw py (open_of_clopen cl)
  obtainₛ Y,diff := ⟪x ∈ P | x ∉ X⟫
  have dy : Decided_d M P Y n := by
    intro x xy y yp eq
    obtain ⟨h,no⟩ := (diff x).mp xy
    exact (diff y).mpr ⟨yp,fun yx => no (dec y yx x h (CantorMass.flip eq))⟩
  have yp : M.MemberSubset Y P := fun x h => ((diff x).mp h).1
  have my := meas_open Z hw py (open_of_clopen (X := Y) ⟨yp,n,hn,dy⟩)
  obtain ⟨b,op,ry⟩ := event_of_meas Z hw random my
  have hb := (reg.1 b).mpr op
  obtain ⟨dis,join⟩ := complement_classes Z hw random reg alg ha hb mx diff rep ry
  obtain ⟨s,_,bs⟩ := ff.2.2 b hb
  obtain ⟨t,_,dt⟩ := ff.2.2 D join.1
  have hr := (data.1.2.1 _ _ ar).1
  have hs := (data.1.2.1 _ _ bs).1
  have ht := (data.1.2.1 _ _ dt).1
  have sum := data.1.2.2 _ _ _ _ _ _ ar bs dt dis join
  have top c (cb : M.mem c B) : ent c D S :=
    (reg.2.2 _ _).mpr ⟨cb,join.1,fun _ h => (((reg.1 _).mp cb).1 _ h).1⟩
  have one (q : Mesh Z hw) : digit ht q = q :=
    Mesh.ext ((data.1.2.1 _ _ dt).2.2.1 top _ _ (digit_entry ht q))
  have fw := small_words Z hw hn pw
  have fa := words_finite Z hw hn wa
  have aw : M.MemberSubset A W := fun x h => (pw _).mpr ((wa x).mp h).2
  obtain ⟨C,wc⟩ := words Z n Y
  have fc := words_finite Z hw hn wc
  have split := split_count Z (hw := hw) fw fa aw fc (by
    intro x
    rw [wc x,diff x,pw x,wa x]
    exact ⟨fun h => ⟨h.2,fun e => h.1.2 e.1⟩,fun h =>
      ⟨⟨(py x).mpr fun i hi => (hw.isOrdinal kp).transitive _ hn i (h.1 i hi),
        fun e => h.2 ⟨e,h.1⟩⟩,h.1⟩⟩)
  let q : Mesh Z hw := ⟨p,hr.1.input_mem_of_pairMember pi⟩
  rw [← digit_at hr (n := q) pi]
  refine (within_iff q (digit hr q) fw fa aw).mpr ⟨digit_le hr q,
    clopen_upper Z hw random reg data xp hn dec rep ar wa pw fa fw q _ (digit_entry hr q),?_⟩
  exact complement_bound Z hr hs ht sum one split
    (fun u => clopen_upper Z hw random reg data yp hn dy ry bs wc pw fc fw u _ (digit_entry hs u)) q

theoremₛ fair_probability : FairProbability_d pairs := by
  intro w P D V B S z hw random reg alg
  obtain ⟨g,h⟩ := exhaustive_probability Z w P D V B S z hw random reg alg
  exact ⟨g,h,fair_of_cell Z hw random reg alg h⟩

def fairProbability : Sentence := ⟨fairProbability_m,fairProbability_m_freeClosed⟩

theoremₛ derives_fairProbability : Derives ZFC fairProbability := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fairProbability_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (fair_probability z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
