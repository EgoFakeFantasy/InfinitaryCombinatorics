import RandomTolls
import RandomResponse
import RandomOver

/-! Apply the random-point game once, uniformly in the sequence of initial positions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S

theoremₛ tolls (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (alg : Algebra_d pairs w P V) (rect : prod W D V) (J k : M.Domain) :
    ∃ L, Tolls_d pairs w P E J D k L ∧ M.MemberSubset L W := by
  obtainₛ L,cut := ⟪a ∈ W | ∃ z X, kpair_sat_l(a,z,X) ∧ ∃ i ∈ w, i ∉ k ∧
    pays_sat_l(P,E,J,z,i,X)⟫ using pairs
  refine ⟨L,?_,fun _ h => ((cut _).mp h).1⟩
  intro z X
  constructor
  · rintro ⟨a,za,ha⟩
    obtain_dep ⟨aw,y,Y,tag',h⟩ := (cut a).mp ha
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M za tag'
    exact ⟨(project Z rect (fun _ h => h) ⟨a,za,aw⟩).1,h⟩
  rintro ⟨hz,i,hi,ik,a⟩
  obtain_dep ⟨j,sj,_⟩ := hw.1.2 i hi
  have meas := meas_open Z hw py (open_of_clopen (paid Z hw py alpha sj a).1)
  obtain_dep ⟨b,code⟩ := (pairs).total z X
  exact ⟨b,code,(cut b).mpr ⟨(rect b).mpr ⟨z,hz,X,(alg X).mpr meas,code⟩,
    z,X,code,i,hi,ik,a⟩⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rate_d / rate_m (w P E J D W k L) in M using I :=
  ⟪tolls_sat_l(w,P,E,J,D,k,L) ∧ L ⊆ W⟫

theoremₛ prune (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (m : aux) (trees : Trees M w S A T B)
    (bank : Stock_d M w A T Q) (space : Arena_d pairs w A Q D)
    (req : Requests_d pairs w S A B T D Q G)
    (pos : ∀ u, M.mem u G → ∃ z C, M.mem z D ∧ KPair_d M u z C) :
    OnHulls pairs w (fun N => ∀ x, Passes_d pairs w E J N x →
      ∀ F, M.mem F N → M.IsSetFunctionFromTo pairs F w D →
        ∃ k, M.mem k w ∧ ∃ z b L, ent k z F ∧ M.mem z N ∧
          Tolls_d pairs w P E J D k L ∧ RandomGame.Outside_d M b x z ∧
          Moves_d M w D G L b N x) := by
  obtain_dep ⟨V,alg⟩ := algebra Z w P
  obtainₛ W,rect := ⟪D × V⟫ using pairs
  let ρ := ((((((Definable.nilEnv w).push w).push P).push E).push J).push D).push W
  let φ : BinarySchema 6 := {
    code := closedₛ rate_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k L : φ.denote ρ k L ↔ Rate_d pairs w P E J D W k L :=
    readₛ rate_sat_l pairs Z.1 ((ρ.push k).push L)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨K,sel⟩ := select_class Z φ ρ _ rel w
    (fun k _ => tolls Z hw py alpha alg rect J k)
  have rate k L (hk : M.mem k w) (kl : ent k L K) : Rate_d pairs w P E J D W k L := by
    obtain_dep ⟨X,kx,r⟩ := sel.2 k hk
    exact sel.1.2 k X L kx kl ▸ r
  have game := board Z hw m trees space req
  have charges : Charges_d pairs w P D G W K := by
    intro k hk
    obtain_dep ⟨L,kl,_⟩ := sel.2 k hk
    refine ⟨⟨L,kl⟩,?_⟩
    intro X kx
    obtain ⟨toll,sub⟩ := rate k X hk kx
    exact ⟨sub,cap Z hw py alpha part bank space hk toll,marked Z trees bank space req game toll⟩
  obtain_dep ⟨a,law⟩ := OnHulls.both Z (reflect_nulls Z hw py alpha part)
    (response_on_hulls Z hw py alg game pos rect charges)
  refine ⟨a,?_⟩
  intro χ I N hull wn an x pass F fn seq
  obtain ⟨rand,play⟩ := law χ I N hull wn an
  obtain_dep ⟨k,hk,z,b,L,kz,zn,kl,safe,moves⟩ := play x (rand x pass) F fn seq
  exact ⟨k,hk,z,b,L,kz,zn,(rate k L hk kl).1,safe,moves⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
