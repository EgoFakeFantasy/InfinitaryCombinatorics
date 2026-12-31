import CategorySplitting
import CategoryOrder

/-! The category incidence system reduces to reaping. -/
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
open WidthCoding InternalRelation

def reaping (M : Structure.{u}) (w : M.Domain) : InternalRelation M :=
  ⟨fun X => M.MemberSubset X w,InfiniteReal_d M w,fun X Y => ¬ Split_d M w Y X⟩

theoremₛ incidence_to_reaping (hw : M.IsOmega w) (space : Space_d pairs w S N) :
    (membership M w S N).Reduces (reaping M w) pairs := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtainₛ U,mem := ⟪Y ∈ P | infiniteReal_sat_l(w,Y)⟫
  have src Y : M.mem Y U ↔ InfiniteReal_d M w Y :=
    (mem Y).trans ⟨And.right,fun h => ⟨(py Y).mpr h.1,h⟩⟩
  obtain_dep ⟨D,idealMem⟩ := ideal Z w S N
  let ρ := ((Definable.nilEnv w).push w).push o
  let φ : BinarySchema 2 := {
    code := closedₛ fibre_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f X : φ.denote ρ f X ↔ Fibre_d M w o f X :=
    readₛ fibre_sat_l M Z.1 ((ρ.push f).push X)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,read⟩ := select_map Z φ ρ
    (X := N) (P := fun f => M.mem f N) (fun _ => Iff.rfl) py rel (by
      intro f _
      obtainₛ X,fibre := ⟪i ∈ w | entry_sat_l(i,o,f)⟫
      exact ⟨X,fun i hi => ((fibre i).mp hi).1,fibre⟩)
  let ρ := (((Definable.nilEnv w).push w).push N).push o
  let φ : BinarySchema 3 := {
    code := closedₛ exceptionsFor_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel Y B : φ.denote ρ Y B ↔ ExceptionsFor_d M w N o Y B :=
    readₛ exceptionsFor_sat_l M Z.1 ((ρ.push Y).push B)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,bad⟩ := select_map Z φ ρ src idealMem rel
    (fun _ => bad_fibres Z hw space ho)
  exact ⟨a,b,fa,fb,fun f X Y B hf _ fx yb no =>
    ((bad Y B yb) f).mpr ⟨hf,X,read f X fx,no⟩⟩

theoremₛ cov_le_reap (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (cv : Cov_d pairs w S N v) (ord : M.IsOrdinal k)
    (up : (reaping M w).Upper pairs k) : v = k ∨ M.mem v k := by
  have num : (membership M w S N).Minimum pairs v := minimum_iff.mpr cv
  exact num.le Z ord ((incidence_to_reaping Z hw space).upper Z ord up)

/-- The same image of a nonmeager family splits not only each single
set but every countable family simultaneously. -/
theoremₛ common_split (hw : M.IsOmega w)
    (pos : BaireCategory.Positive_d M w S N X) (count : M.CardinalLessOrEqual pairs L w)
    (inf : ∀ Y, M.mem Y L → InfiniteReal_d M w Y)
    {a b} (fa : Maps pairs (membership M w S N).left (reaping M w).left a)
    (fb : Maps pairs (reaping M w).right (membership M w S N).right b)
    (transfer : ∀ f A Y B, M.mem f N → InfiniteReal_d M w Y → Entry_d M f A a →
      Entry_d M Y B b → ¬ Split_d M w Y A → M.mem f B) :
    ∃ f, M.mem f X ∧ ∃ A, Entry_d M f A a ∧ ∀ Y, M.mem Y L → Split_d M w Y A := by
  obtain_dep ⟨D,size,small,ran⟩ := fb.image Z (hw.isOrdinal kp) count inf
  apply Classical.byContradiction
  intro no
  apply pos.2
  apply countable_union Z hw size (fun B hb => (small B hb).2)
  intro f hf
  obtain_dep ⟨A,_,fx⟩ := fa.2 f (pos.1 f hf)
  have bad : ∃ Y, M.mem Y L ∧ ¬ Split_d M w Y A := by
    apply Classical.byContradiction
    intro none
    exact no ⟨f,hf,A,fx,fun Y hy => Classical.byContradiction fun fail => none ⟨Y,hy,fail⟩⟩
  obtain_dep ⟨Y,hy,miss⟩ := bad
  obtain_dep ⟨B,_,yb⟩ := fb.2 Y (inf Y hy)
  exact ⟨B,(ran B).mpr ⟨Y,hy,yb⟩,transfer f A Y B (pos.1 f hf) (inf Y hy) fx yb miss⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
