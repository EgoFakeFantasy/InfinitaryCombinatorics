import Formalizations.UniversalNull.MissingWords
import Formalizations.UniversalNull.RandomUniformCells
import Formalizations.UniversalNull.SlicePartition

/-! Every positive residue whose voter sees the event meets its
measurable representative. Off the error and a null set the missing
cylinders therefore lie in the representative. -/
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
    (pan : Panel_d pairs B S z D F)
    (through : ∀ Y, M.mem Y D → ∀ a, M.mem a B → M.mem Y a → Vote_d M F a Y)

include hw random in
theoremₛ event_of_meas (mx : Meas_d pairs w P X) :
    ∃ a, Ropen_d D V D a ∧ Represents_d pairs w P D X a := by
  obtainₛ a,cut := ⟪Y ∈ D | CantorMass.almost_sat_l(w,P,Y,X)⟫ using pairs
  exact ⟨a,represents_open Z hw random mx cut,cut⟩

include hw random in
theoremₛ common_point (hd : M.mem T D) (ax : Almost_d pairs w P T X)
    (ay : Almost_d pairs w P T Y) : ∃ x, M.mem x X ∧ M.mem x Y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨mt,pos⟩ := (random.1 _).mp hd
  apply pos
  refine ⟨mt.1,?_⟩
  intro i hi
  obtain ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain ⟨U,err,miss⟩ := ax _ hj
  obtain ⟨V,err',miss'⟩ := ay _ hj
  obtain ⟨W,⟨op,light⟩,un⟩ := error_add Z hw random.2.1.1 hj sj.predecessor_mem err err'
  refine ⟨W,op,light,?_⟩
  intro x hx
  by_cases mem : M.mem x X
  · exact (un _).mpr (.inr (miss' x hx fun m => no ⟨x,mem,m⟩))
  exact (un _).mpr (.inl (miss x hx mem))

include hw random reg pan through in
theoremₛ vote_hits (ha : M.mem a B) (rep : Represents_d pairs w P D X a)
    (yd : M.mem Y D) (hit : Vote_d M F a Y) : ∃ x, M.mem x X ∧ M.mem x Y := by
  obtain ⟨b,op,ry⟩ := event_of_meas Z hw random ((random.1 Y).mp yd).1
  have hb := (reg.1 b).mpr op
  have yb := (ry Y).mpr ⟨yd,almost_incl Z hw P (fun _ h => h)⟩
  obtain ⟨W,yw,aw⟩ := hit
  have bw := (vote_at Z pan yw b).mp (through Y yd b hb yb)
  obtain ⟨_,_,_,states⟩ := pan
  have base := (states Y W yw).1
  obtain ⟨d,dw,da,db⟩ := base.2.2.2 _ aw _ bw
  obtain ⟨T,td⟩ := Insertion.nonempty_open Z reg (show d ≠ z from fun e => base.2.1 (e ▸ dw))
  have u := (rep T).mp (((reg.2.2 _ _).mp da).2.2 _ td)
  have v := (ry T).mp (((reg.2.2 _ _).mp db).2.2 _ td)
  exact common_point Z hw random u.1 u.2 v.2

include hw random reg pan through in
theoremₛ missing_cover (ha : M.mem a B) (rep : Represents_d pairs w P D X a)
    (test : M.mem X T) (unif : UniformCells_d M P T U n)
    (cells : ResidualCells_d pairs w P D U n Q) (cut : Missing_d M P U Q F n a C) :
    ∃ N, Null_d pairs w P N ∧ ∀ x, M.mem x C → ¬ M.mem x U → ¬ M.mem x N → M.mem x X := by
  obtain ⟨N,nu,cover⟩ := cells.2.2
  refine ⟨N,nu,?_⟩
  intro x xc xu xn
  obtain ⟨xp,yes⟩ := (cut x).mp xc
  obtain ⟨Y,yq,res⟩ := cover x xp xu xn
  obtain ⟨y,yx,yy⟩ := vote_hits Z hw random reg pan through ha rep (cells.1 _ yq) (yes Y yq res)
  obtain ⟨_,yu,xy⟩ := (res y).mp yy
  exact unif X test y yx yu x xp xu (CantorMass.flip xy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
