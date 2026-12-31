import SilverThinning
import BoundPrediction

/-! Answering bounded names on a prepared front, with no restriction on the amount of finite information read per cone. -/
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

variable (M : Structure.{u}) in
set_predicate Answers_d / answers_m (ω H d q) in M :=
  ⟪∀ i ∈ d, Bounding.answers_sat_l(ω,H,i,q)⟫

include Z in
/-- Read a whole initial segment on a single condition. -/
theoremₛ answers (hw : M.IsOmega ω) (table : Bounding.Table M ω A T H)
    (hd : M.mem d ω) (hp : M.mem p A) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Answers_d M ω H d q := by
  obtain_dep ⟨f,fn,read⟩ := Bounding.choose_answers Z hw table hp
  obtain_dep ⟨q,hq,qp,hit⟩ := read d hd
  refine ⟨q,hq,qp,?_⟩
  intro i hi
  obtain_dep ⟨x,hx,ix⟩ := fn.2.2 i ((hw.isOrdinal kp).transitive d hd i hi)
  exact ⟨x,hx,hit i hi x ix⟩

section
variable (I : kpair_convention_l.Interpretation M)

/-- Each node on the level supplies a single condition deciding the
entire segment. All future refinements can still use these conditions. -/
set_predicate Responds_d / responds_m (ω A H q m d) in M using I :=
  ⟪∀ x ∈ q, Formula.satisfies_isSequenceOfLength_iff(x,m) →
    ∃ r ∈ A, above_sat_l(x,q,r) ∧ answers_sat_l(ω,H,d,r)⟫

set_predicate Reserve_d / reserve_m (ω B L) in M using I :=
  ⟪∃ n p, kpair_sat_l(L,n,p) ∧ ∃ m ∈ ω, prepared_sat_l(ω,B,p,n,m)⟫

set_predicate Next_d / next_m (ω B A H F L K) in M using I :=
  ⟪∀ n p m q, kpair_sat_l(L,n,p) → kpair_sat_l(K,m,q) →
    prepared_sat_l(ω,B,p,n,m) ∧ keeps_sat_l(m,p,q) ∧
      ∃ d, entry_sat_l(m,d,F) ∧ Responds_d(ω,A,H,q,m,d)⟫
end

/-- Read up to d on the prepared front and thin above it for the next
round. The new front is prepared before the next threshold is used. -/
theoremₛ answer_front (hw : M.IsOmega ω) (pos : ord)
    (table : Bounding.Table M ω A T H) (hp : M.mem p A) (hm : M.mem m ω) (hd : M.mem d ω) :
    ∃ q, M.mem q A ∧ Keeps_d pairs m p q ∧ Responds_d pairs ω A H q m d ∧
      ∃ k, M.mem k ω ∧ Prepared_d pairs ω B q m k := by
  obtainₛ D,law := ⟪r ∈ A | answers_sat_l(ω,H,d,r)⟫
  have nz r (hr : M.mem r A) : r ≠ A := fun e => KP.mem_irrefl_d kp A (e ▸ hr)
  have dense : Dense_set_d M A T A D := by
    refine ⟨fun r hr => ⟨((law r).mp hr).1,nz r ((law r).mp hr).1⟩,?_⟩
    intro r hr _
    obtain_dep ⟨u,hu,ur,decision⟩ := answers Z hw table hd hr
    exact ⟨u,⟨hu,nz u hu,ur⟩,(law u).mpr ⟨hu,decision⟩⟩
  obtain_dep ⟨u,hu,keep,hit⟩ := handles Z hw pos hp hm dense
  obtain_dep ⟨k,q,hk,hq,thin,ready⟩ := thin Z hw pos hu hm
  refine ⟨q,hq,⟨go thin.1 keep.1,fun x hx lx => thin.2 x (keep.2 x hx lx) lx⟩,?_,k,hk,ready⟩
  intro x hx lx
  obtain_dep ⟨r,hr,rd,cover⟩ := hit x (thin.1 x hx) lx
  exact ⟨r,hr,fun y hy => cover y (thin.1 y hy),((law r).mp rd).2⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
