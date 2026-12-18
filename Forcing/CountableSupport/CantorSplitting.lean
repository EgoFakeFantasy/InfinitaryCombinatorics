import CantorUnsplit

/-! Null incidence reduces to reaping, and every positive family is ω-splitting. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open WidthCoding InternalRelation

theoremₛ exceptions_map (hw : M.IsOmega w) (power : pow P w) :
    ∃ b, Maps pairs (InfiniteReal_d M w) (Null_d pairs w P) b ∧
      ∀ Y B, ent Y B b → Failures_d M w P Y B := by
  obtainₛ U,mem := ⟪Y ∈ P | infiniteReal_sat_l(w,Y)⟫
  have src Y : M.mem Y U ↔ InfiniteReal_d M w Y :=
    (mem Y).trans ⟨And.right,fun h => ⟨(power Y).mpr h.1,h⟩⟩
  obtain_dep ⟨I,read⟩ := ideal Z w P
  let ρ := ((Definable.nilEnv w).push w).push P
  let φ : BinarySchema 2 := {
    code := closedₛ failures_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel Y B : φ.denote ρ Y B ↔ Failures_d M w P Y B :=
    readₛ failures_sat_l M ((ρ.push Y).push B)
      (.bound 3) (.bound 2) (.bound 1) .newest
  exact select_map Z φ ρ src read rel (fun _ => failures Z hw power)

/-- Use a real as its own splitter and an infinite set as its set
of non-splitters. Both maps belong to the model. -/
theoremₛ incidence_to_reaping (hw : M.IsOmega w) (power : pow P w) :
    (membership pairs w P).Reduces (BaireCategory.reaping M w) pairs := by
  obtain_dep ⟨a,fa,same⟩ := BaireCategory.identity_map Z power
  obtain_dep ⟨b,fb,law⟩ := exceptions_map Z hw power
  refine ⟨a,b,⟨fa.1,fun x hx => fa.2 x ((power x).mp hx)⟩,fb,?_⟩
  intro x y Y B hx _ xy yb bad
  have eq := same x y xy
  subst y
  exact (law Y B yb x).mpr ⟨hx,bad⟩

theoremₛ cov_le_reap (hw : M.IsOmega w) (power : pow P w)
    (cv : Cov_d pairs w P v) (ord : M.IsOrdinal k)
    (up : (BaireCategory.reaping M w).Upper pairs k) : v = k ∨ M.mem v k :=
  ((cov_iff pairs).mp cv).le Z ord ((incidence_to_reaping Z hw power).upper Z ord up)

/-- The same member of a positive set splits every row. -/
theoremₛ simultaneous (hw : M.IsOmega w) (power : pow P w)
    (pos : Positive_d pairs w P X) : OmegaSplit_d M w X := by
  obtain_dep ⟨b,fb,law⟩ := exceptions_map Z hw power
  refine ⟨fun x hx => (power x).mp (pos.1 x hx),?_⟩
  intro Y many
  obtain_dep ⟨L,count,inf,rows⟩ := BaireCategory.collect_rows Z hw many
  obtain_dep ⟨D,size,small,ran⟩ := fb.image Z (hw.isOrdinal kp) count inf
  obtainₛ U,un := ⟪⋃D⟫
  obtain_dep ⟨x,hx,out⟩ := pos.2 U (countable_union Z hw power size small (fun z => (un z).mp))
  refine ⟨x,hx,?_⟩
  intro i hi j hj
  obtain_dep ⟨A,ha,row⟩ := rows i hi
  obtain_dep ⟨B,_,ab⟩ := fb.2 A (inf A ha)
  have split : Split_d M w A x := by
    apply Classical.byContradiction
    intro no
    exact out ((un x).mpr ⟨B,(ran B).mpr ⟨A,ha,ab⟩,(law A B ab x).mpr ⟨pos.1 x hx,no⟩⟩)
  obtain_dep ⟨⟨p,hp,jp,pa⟩,q,hq,jq,qa⟩ := split j hj
  exact ⟨⟨p,((row p).mp hp).1,jp,pa,((row p).mp hp).2⟩,
    q,((row q).mp hq).1,jq,qa,((row q).mp hq).2⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
