import CantorMatches
import StemDifference
import CantorMiddle

/-! Two cross inequalities by internal prefix coding. -/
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

open WidthCoding

/-- Prefix coding and singleton rows give both cross inequalities
with the same pair of internal maps. The two conclusions have
opposite directions and interchange the dual. -/
theoremₛ cross {R' : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (power : pow P w)
    (diff : ∀ s g, R' s g ↔ ¬ Stem.Matches_d M w s g) :
    (membership pairs w P).Reduces (functions pairs w R').dual pairs ∧
    (functions pairs w R').Reduces (membership pairs w P).dual pairs := by
  obtain_dep ⟨I,mem⟩ := ideal Z w P
  obtain_dep ⟨B,dict⟩ := book Z w P
  obtain_dep ⟨E,names⟩ := countable_book Z hw power dict
  obtain_dep ⟨h,fh,single⟩ := one_row Z hw
  obtain_dep ⟨f,ff,pay⟩ := allowances Z hw fh
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push P).push E).push f
  let φ : BinarySchema 4 := {
    code := closedₛ prefixes_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x g : φ.denote ρ x g ↔ Prefixes_d M w P E f x g :=
    readₛ prefixes_sat_l M Z.1 ((ρ.push x).push g)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,enc⟩ := select_map Z φ ρ (X := P) (P := fun x => M.mem x P)
    (fun _ => Iff.rfl) space rel (fun x _ => prefixes Z dict names ff x)
  let ρ := (((((Definable.nilEnv w).push w).push P).push B).push f).push E
  let φ : BinarySchema 5 := {
    code := closedₛ decode_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s Y : φ.denote ρ s Y ↔ Decode_d pairs w P B f E s Y :=
    readₛ decode_sat_l pairs Z.1 ((ρ.push s).push Y)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,dec⟩ := select_map Z φ ρ space mem rel
    (fun s fs => decode Z hw power dict names fh ff pay (single s fs))
  have hit x g s Y (xp : M.mem x P) (xg : ent x g a) (sy : ent s Y b)
      (m : Stem.Matches_d M w s g) : M.mem x Y := by
    obtain_dep ⟨q,fq,xq⟩ := fa.2 x xp
    obtain_dep ⟨_,_,fn⟩ := fa.1
    have eq := fn.1.2 x q g xq xg
    subst q
    exact match_mem Z hw power dict ff xp fq (enc x g xg) (dec s Y sy) m
  exact ⟨⟨a,b,fa,fb,fun x g s Y xp _ xg sy no => hit x g s Y xp xg sy
    (Classical.byContradiction fun h => no ((diff s g).mpr h))⟩,
    ⟨b,a,fb,fa,fun s Y x g _ xp sy xg out => (diff s g).mpr
      (fun m => out (hit x g s Y xp xg sy m))⟩⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
