import BinaryAnswers

/-! A fusion schedule for Sacks and Silver using arbitrarily long finite blocks. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

/-- A usual binary fusion run with a response on the next front. -/
def Schedule (I : kpair_convention_l.Interpretation M) (ω B A H F J : M.Domain) : Prop :=
  ∀ i j n u m v, M.SuccessorOf j i → Frame_d M J i n u → Frame_d M J j m v →
    Prepared_d I ω B u n m ∧ ∃ d, Entry_d M m d F ∧ Responds_d I ω A H v m d

/-- Put the existence of a prepared next front in the space of
admissible frames. The single-step relation is then total on this
space. No recursion over the external natural numbers is used. -/
theoremₛ schedule (hw : M.IsOmega ω) (pos : ord) (empty : ∀ i, ¬ M.mem i o)
    (ho : M.mem o ω) (hp : M.mem p A) (table : Bounding.Table M ω A T H)
    (threshold : M.IsSetFunctionFromTo pairs F ω ω) :
    ∃ z J, M.MemberSubset z p ∧ Run pairs ω B A T o A J z ∧ Schedule pairs ω B A H F J := by
  obtainₛ P,prod := ⟪ω × A⟫ using pairs
  obtainₛ X,law := ⟪L ∈ P | reserve_sat_l(ω,B,L)⟫ using pairs
  obtain_dep ⟨m,z,hm,hz,keep,ready⟩ := thin Z hw pos hp ho
  obtain_dep ⟨Y,oz⟩ := pairs.total o z
  have start := (law Y).mpr ⟨(prod Y).mpr ⟨o,ho,z,hz,oz⟩,o,z,oz,m,hm,ready⟩
  let ρ := (((((Definable.nilEnv F).push ω).push B).push A).push H).push F
  let φ : UnarySchema (5+2) := {
    code := closedₛ next_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 1) .newest }
  have read i L K : φ.denote ((ρ.push i).push L) K ↔ Next_d pairs ω B A H F L K :=
    readₛ next_sat_l pairs Z.1 (((ρ.push i).push L).push K)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest
  obtain_dep ⟨J,fn,init,steps⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw start (by
    intro i L _ hl
    obtain_dep ⟨lp,n,u,nu,k,hk,prep⟩ := (law L).mp hl
    obtain_dep ⟨a,_,v,hv,av⟩ := (prod L).mp lp
    obtain ⟨rfl,rfl⟩ := pairs.injective nu av
    obtain_dep ⟨d,hd,kd⟩ := threshold.2.2 k hk
    obtain_dep ⟨r,hr,sub,resp,more⟩ := answer_front Z hw pos table hv hk hd
    obtain_dep ⟨K,kr⟩ := pairs.total k r
    refine ⟨K,(law K).mpr ⟨(prod K).mpr ⟨k,hk,r,hr,kr⟩,k,r,kr,more⟩,(read i L K).mpr ?_⟩
    intro c x b y cx by'
    obtain ⟨rfl,rfl⟩ := pairs.injective nu cx
    obtain ⟨rfl,rfl⟩ := pairs.injective kr by'
    exact ⟨prep,sub,d,kd,resp⟩)
  have next i j L K ij il jk := (read i L K).mp (steps i j L K ij il jk)
  refine ⟨z,J,keep.1,run_of_steps Z hw pos fn ?_ ?_ ?_,?_⟩
  · intro L hl
    obtain_dep ⟨n,hn,u,hu,nu⟩ := (prod L).mp ((law L).mp hl).1
    exact ⟨n,u,hn,hu,hu,nu⟩
  · intro i hi
    have eq := Z.1.eq_of_same_members i o (fun x => ⟨fun h => (hi x h).elim,fun h => (empty x h).elim⟩)
    subst i
    exact ⟨Y,init o empty,oz⟩
  · intro i j L K ij il jk n u m v nu mv
    obtain ⟨front,sub,_⟩ := next i j L K ij il jk n u m v nu mv
    exact ⟨front.1,sub,fun D task => task.1.elim (fun c h => (empty c h.2).elim)⟩
  rintro i j n u m v ij ⟨L,il,nu⟩ ⟨K,jk,mv⟩
  obtain ⟨front,_,resp⟩ := next i j L K ij il jk n u m v nu mv
  exact ⟨front,resp⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
