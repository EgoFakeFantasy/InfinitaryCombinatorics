import Formalizations.UniversalNull.LevelCounts
import Formalizations.UniversalNull.RandomResidualCells
import Formalizations.UniversalNull.TrialSlice

/-! A word is counted as missing if it has no nonvoting positive
residue. Trials may include redundant voters. The two counting bounds
below work without imposing a converse on ResidualCells. -/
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

variable (M : Structure.{u}) in
set_predicate Missing_d / missing_m (P U Q F n a C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ P ∧ ∀ Y ∈ Q, residue_sat_l(P,U,n,x,Y) → vote_sat_l(F,a,Y)⟫

include Z in
theoremₛ missing_set (P U Q F n a : M.Domain) :
    ∃ C, Missing_d M P U Q F n a C ∧ Decided_d M P C n := by
  obtainₛ C,cut := ⟪x ∈ P | ∀ Y ∈ Q, residue_sat_l(P,U,n,x,Y) → vote_sat_l(F,a,Y)⟫
  refine ⟨C,cut,?_⟩
  intro x xc y yp xy
  refine (cut _).mpr ⟨yp,?_⟩
  intro Y yq res
  exact ((cut x).mp xc).2 Y yq fun t => (res t).trans (and_congr_right fun _ =>
    and_congr_right fun _ => ⟨link xy,link (CantorMass.flip xy)⟩)

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (hn : M.mem n w) (cells : ResidualCells_d pairs w P D U n Q)
    (cut : Missing_d M P U Q F n a C) (wa : Words_d M n C A)
    (pw : pow W n) (mask : Slice_d M F a Q H)

include hw random hn cells cut wa pw mask in
theoremₛ outside_injection
    (xa : ∀ x, M.mem x X ↔ M.mem x W ∧ ¬ M.mem x A)
    (yh : ∀ Y, M.mem Y E ↔ M.mem Y Q ∧ ¬ M.mem Y H) : card X E := by
  have py := random.2.1.1
  obtainₛ g,fg,read := ⟪x ∈ X ↦ Y ∈ E | residue_sat_l(P,U,n,x,Y)⟫ using pairs
  case total =>
    intro x hx
    obtain ⟨xw,no⟩ := (xa x).mp hx
    have xn := (pw x).mp xw
    have xp := (py x).mpr fun i h => (hw.isOrdinal kp).transitive _ hn i (xn i h)
    apply Classical.byContradiction
    intro bad
    exact no ((wa x).mpr ⟨(cut x).mpr ⟨xp,fun Y _ r => (bad ⟨Y,r⟩).elim⟩,xn⟩)
  case unique =>
    exact fun _ _ _ _ h e => Z.1.eq_of_same_members _ _ fun i => (h i).trans (e i).symm
  case bound =>
    intro x Y hx res
    obtain ⟨xw,no⟩ := (xa x).mp hx
    have xn := (pw x).mp xw
    have xp := (py x).mpr fun i h => (hw.isOrdinal kp).transitive _ hn i (xn i h)
    have ne : ∀ Z', Residue_d M P U n x Z' → Z' = Y :=
      fun _ e => Z.1.eq_of_same_members _ _ fun i => (e i).trans (res i).symm
    apply Classical.byContradiction
    intro bad
    apply no
    refine (wa x).mpr ⟨(cut x).mpr ⟨xp,?_⟩,xn⟩
    intro Z' zq e
    have eq := ne _ e
    subst Z'
    exact Classical.byContradiction fun nv =>
      bad ((yh Y).mpr ⟨zq,fun h => nv ((mask _).mp h).2⟩)
  refine ⟨g,fg,?_⟩
  intro x y Y xy yy
  obtain ⟨xX,rx⟩ := (read x Y).mp xy
  obtain ⟨yX,ry⟩ := (read y Y).mp yy
  have hY := ((yh _).mp (fg.output_mem_of_pairMember xy)).1
  obtain ⟨N,nu,_⟩ := cells.2.2
  obtain ⟨v,hv⟩ := show ∃ v, M.mem v Y from Classical.byContradiction fun no =>
    ((random.1 _).mp (cells.1 _ hY)).2 (null_sub Z nu (fun i h => (no ⟨i,h⟩).elim))
  have eq := link ((rx v).mp hv).2.2 (CantorMass.flip ((ry v).mp hv).2.2)
  have sub t (h : M.mem t X) := (pw t).mp ((xa _).mp h).1
  exact Z.1.eq_of_same_members _ _ fun i =>
    ⟨fun e => (eq i (sub x xX _ e)).mp e,fun e => (eq i (sub y yX _ e)).mpr e⟩

theoremₛ split_count {hw : M.IsOmega w} (fB : fin B) (fA : fin A) (sub : M.MemberSubset A B)
    (fX : fin X) (cut : ∀ i, M.mem i X ↔ M.mem i B ∧ ¬ M.mem i A) :
    size Z hw fB = size Z hw fA + size Z hw fX := by
  refine size_add fA fX (fun i h => ((cut _).mp h.2).2 h.1) ?_ fB
  intro i
  rw [cut i]
  exact ⟨fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩,fun e => e.elim (sub i) And.left⟩

include hw random hn cells cut wa pw mask in
theoremₛ missing_counts (fw : fin W) (fa : fin A) (fq : fin Q) (fh : fin H) :
    size Z hw fh ≤ size Z hw fa ∧
    size Z hw fw + size Z hw fh ≤ size Z hw fq + size Z hw fa := by
  obtainₛ X,xa := ⟪x ∈ W | x ∉ A⟫
  obtainₛ E,yh := ⟪Y ∈ Q | Y ∉ H⟫
  have fx := ZF.finite_subset_l pairs zf fw (Y := X) (fun i h => ((xa i).mp h).1)
  have fe := ZF.finite_subset_l pairs zf fq (Y := E) (fun i h => ((yh i).mp h).1)
  have xw := split_count Z (hw := hw) fw fa (fun x h => (pw x).mpr ((wa x).mp h).2) fx xa
  have eq := split_count Z (hw := hw) fq fh (slice_sub mask) fe yh
  have bx := (size_le (Z := Z) (hw := hw) fx fe).mpr
    (outside_injection Z hw random hn cells cut wa pw mask xa yh)
  have count : size Z hw fw + size Z hw fh ≤ size Z hw fq + size Z hw fa := by
    rw [xw,eq]
    exact le_trans (add_le_add_left (add_le_add_right bx _) _) (le_of_eq (by ac_rfl))
  have le := (size_le (Z := Z) (hw := hw) fq fw).mpr (cells.2.1 _ pw)
  exact ⟨le_of_add_le_add_left (le_trans count (add_le_add_left le _)),count⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
