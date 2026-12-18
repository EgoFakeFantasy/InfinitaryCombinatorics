import RandomGame
import HullChoice

/-! Random points over the actual elementary submodels of a proper iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass RowQuotient YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Random_d / random_m (w P N x) in M using J :=
  ⟪x ∈ P ∧ ∀ X ∈ N, null_sat_l(w,P,X) → x ∉ X⟫

theoremₛ randoms (hw : M.IsOmega w) (py : pow P w) (count : card N w)
    (pos : ¬ Null_d pairs w P X) (sub : M.MemberSubset X P) :
    ∃ x, M.mem x X ∧ Random_d pairs w P N x := by
  obtainₛ I,cut := ⟪Y ∈ N | null_sat_l(w,P,Y)⟫ using pairs
  apply Classical.byContradiction
  intro bad
  apply pos
  apply countable_union Z hw py (trans Z (inc Z (fun Y h => ((cut Y).mp h).1)) count)
    (fun Y h => ((cut Y).mp h).2)
  intro x hx
  apply Classical.byContradiction
  intro no
  exact bad ⟨x,hx,sub x hx,fun Y hy nul e => no ⟨Y,(cut Y).mpr ⟨hy,nul⟩,e⟩⟩

theoremₛ hull_countable (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (hn : M.mem H N) (count : card H w) : M.MemberSubset H N := by
  obtain_dep ⟨hw,reg,lt,hh,_,_,_,_,_,model,sub,elem⟩ := hull
  exact selem_countable_subset_l pairs model.2 Z hw reg lt hh sub elem wn hn count

/-- A single set, chosen before taking the elementary hull, suffices
to enforce the given closure or reflection principle. -/
def OnHulls (J : kpair_convention_l.Interpretation M) (w : M.Domain)
    (law : M.Domain → Prop) : Prop :=
  ∃ F, ∀ χ I N, Hsub_d J w χ I N → M.mem w N → M.mem F N → law N

theoremₛ OnHulls.both {A B : M.Domain → Prop} (a : OnHulls pairs w A)
    (b : OnHulls pairs w B) : OnHulls pairs w (fun N => A N ∧ B N) := by
  obtain_dep ⟨F,f⟩ := a
  obtain_dep ⟨G,g⟩ := b
  obtain_dep ⟨t,code⟩ := pairs.total F G
  refine ⟨t,?_⟩
  intro χ I N hull wn tn
  obtain ⟨fn,gn⟩ := hull_coords Z hull tn code
  exact ⟨f χ I N hull wn fn,g χ I N hull wn gn⟩

variable (M : Structure.{u}) in
set_predicate Difference_d / difference_m (t V) in M :=
  ⟪∃ X Y, kpair_sat_l(t,X,Y) ∧ ∀ x, x ∈ V ↔ x ∈ X ∧ x ∉ Y⟫

/-- Evaluating a Boolean inclusion on a random point requires the
null difference to be in the hull. Neither representative is assumed
to contain the other literally. -/
theoremₛ respect (w P : M.Domain) : OnHulls pairs w (fun N =>
    ∀ x, Random_d pairs w P N x → ∀ X Y, M.mem X N → M.mem Y N →
      M.MemberSubset X P → M.MemberSubset Y P → Almost_d pairs w P X Y →
        M.mem x X → M.mem x Y) := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ W,rect := ⟪Q × Q⟫ using pairs
  let φ : BinarySchema 0 := { code := closedₛ difference_m (.bound 1) .newest }
  have law t V : φ.denote (Definable.nilEnv w) t V ↔ Difference_d M t V :=
    readₛ difference_sat_l M Z.1 (((Definable.nilEnv w).push t).push V) (.bound 1) .newest
  obtain_dep ⟨F,f⟩ := select_class Z φ (Definable.nilEnv w) _ law W (by
    intro t ht
    obtain_dep ⟨X,_,Y,_,code⟩ := (rect t).mp ht
    obtainₛ V,diff := ⟪x ∈ X | x ∉ Y⟫
    exact ⟨V,X,Y,code,diff⟩)
  refine ⟨F,?_⟩
  intro χ I N hull _ fn x rand X Y xn yn xs ys le hx
  obtain_dep ⟨t,code⟩ := pairs.total X Y
  obtain_dep ⟨V,vn,U,L,tag,diff⟩ := f.lookup Z hull fn (hull_pair Z hull xn yn code)
    ((rect t).mpr ⟨X,(pq X).mpr xs,Y,(pq Y).mpr ys,code⟩)
  obtain ⟨rfl,rfl⟩ := pairs.injective code tag
  exact Classical.byContradiction fun h =>
    rand.2 V vn ((almost_null Z xs diff).mp le) ((diff x).mpr ⟨hx,h⟩)

end RandomGame
end InfinitaryCombinatorics.CountableSupport
