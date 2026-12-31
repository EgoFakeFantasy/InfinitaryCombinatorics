import CategoryReaping
import CategoryEquality

/-! An upper witness for simultaneous splitting of size non(ℳ). -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
variable (M : Structure.{u}) in
set_predicate FibreRow_d / fibreRow_m (w Y i A) in M :=
  ⟪∀ t, t ∈ A ↔ t ∈ w ∧ entry_sat_l(i,t,Y)⟫

theoremₛ collect_rows (hw : M.IsOmega w) (many : ManyRows_d M w Y) :
    ∃ L, M.CardinalLessOrEqual pairs L w ∧ (∀ A, M.mem A L → InfiniteReal_d M w A) ∧
      ∀ i, M.mem i w → ∃ A, M.mem A L ∧ FibreRow_d M w Y i A := by
  obtainₛ P,py := ⟪𝒫(w)⟫
  let ρ := ((Definable.nilEnv w).push w).push Y
  let φ : BinarySchema 2 := {
    code := closedₛ fibreRow_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i A : φ.denote ρ i A ↔ FibreRow_d M w Y i A :=
    readₛ fibreRow_sat_l M Z.1 ((ρ.push i).push A)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
    intro i _
    obtainₛ A,row := ⟪t ∈ w | entry_sat_l(i,t,Y)⟫
    exact ⟨A,(py A).mpr (fun t ht => ((row t).mp ht).1),(rel i A).mpr row⟩)
  obtainₛ L,ran := ⟪ranₛ(F)⟫
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  refine ⟨L,small_range Z (hw.isOrdinal kp) refl fn.1 fn.2.1 ran,?_,?_⟩
  · intro A ha
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    refine ⟨(py A).mp (fn.output_mem_of_pairMember ia),fun n hn => ?_⟩
    obtain_dep ⟨m,hm,nm,im⟩ := many i (fn.input_mem_of_pairMember ia) n hn
    exact ⟨m,((rel i A).mp (law i A ia) m).mpr ⟨hm,im⟩,nm⟩
  intro i hi
  obtain_dep ⟨A,ia⟩ := (fn.2.1 i).mp hi
  exact ⟨A,(ran A).mpr ⟨i,ia⟩,(rel i A).mp (law i A ia)⟩

/-- The quantifier for the splitter precedes the row index. -/
theoremₛ omega_split_of_non (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (non : Non_d pairs w S N n) :
    ∃ B, M.CardinalLessOrEqual pairs B n ∧ OmegaSplit_d M w B := by
  obtain_dep ⟨a,b,fa,fb,law⟩ := incidence_to_reaping Z hw space
  obtain_dep ⟨X,size,pos⟩ := non.2.1
  obtain_dep ⟨B,cap,sub,ran⟩ := fa.image Z non.1.1 size pos.1
  refine ⟨B,cap,sub,?_⟩
  intro Y many
  obtain_dep ⟨L,count,inf,rows⟩ := collect_rows Z hw many
  obtain_dep ⟨f,hf,A,fa',all⟩ := common_split Z hw pos count inf fa fb law
  refine ⟨A,(ran A).mpr ⟨f,hf,fa'⟩,?_⟩
  intro i hi j hj
  obtain_dep ⟨U,hu,row⟩ := rows i hi
  obtain_dep ⟨⟨p,hp,jp,pa⟩,q,hq,jq,qa⟩ := all U hu j hj
  exact ⟨⟨p,((row p).mp hp).1,jp,pa,((row p).mp hp).2⟩,
    q,((row q).mp hq).1,jq,qa,((row q).mp hq).2⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
