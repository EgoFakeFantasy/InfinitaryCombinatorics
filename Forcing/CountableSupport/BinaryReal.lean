import BinaryProper
import MillerBranch

/-! The new real at a Sacks or Silver coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω B S A T p q r s t x y u v a n m k i j f g : M.Domain} {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

theoremₛ reaches (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A)
    (hi : M.mem i ω) : Reached_d M p i := by
  have h := ((pos.cond p).mp hp).1
  obtain_dep ⟨o,ho,_⟩ := h.2.2.2.1
  obtain_dep ⟨j,ji,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨s,hs,len,_⟩ := through Z hw h ho hj
  obtain_dep ⟨x,ix⟩ := (len.2.2 i).mp ji.predecessor_mem
  exact ⟨s,hs,x,ix⟩

theoremₛ fixes (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A)
    (hs : M.mem s p) (ix : Entry_d M i x s) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Fixes_d M q i x := by
  obtain_dep ⟨q,hq,cut⟩ := narrow Z hw pos hp hs
  have sub : M.MemberSubset q p := fun t ht => ((cut t).mp ht).1
  have h := ((pos.cond p).mp hp).1
  refine ⟨q,hq,(pos.edge q p).mpr ⟨hq,hp,sub⟩,?_⟩
  rintro t ht y ⟨c,cy,ct⟩
  rcases ((cut t).mp ht).2 with ts | st
  · obtain_dep ⟨_,_,fn⟩ := (h.2.1 s).mp (h.2.2.1.1 s hs)
    exact fn.1.2 i y x ⟨c,cy,ts c ct⟩ ix
  obtain_dep ⟨_,_,fn⟩ := (h.2.1 t).mp (h.2.2.1.1 t (sub t ht))
  obtain_dep ⟨d,dx,ds⟩ := ix
  exact fn.1.2 i y x ⟨c,cy,ct⟩ ⟨d,dx,st d ds⟩

variable {G : M.Domain → Prop}

theoremₛ decides (hw : M.IsOmega ω) (pos : ord) (gen : Generic_d M A T A G)
    (hi : M.mem i ω) : ∃ p, G p ∧ Decides_d M ω i p := by
  let ρ := ((Definable.nilEnv ω).push ω).push i
  let φ : UnarySchema 2 := { code := closedₛ decides_m (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Decides_d M ω i p :=
    readₛ decides_sat_l M Z.1 (ρ.push p) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨p,hp,h⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨s,hs,x,ix⟩ := reaches Z hw pos hp hi
    have h := ((pos.cond p).mp hp).1
    obtain_dep ⟨_,_,fn⟩ := (h.2.1 s).mp (h.2.2.1.1 s hs)
    obtain_dep ⟨q,hq,qp,fix⟩ := fixes Z hw pos hp hs ix
    exact ⟨q,hq,qp,(read q).mpr ⟨x,(hw.isOrdinal kp).transitive B
      (two_nat Z hw h.1) x (fn.output_mem_of_pairMember ix),fix⟩⟩)
  exact ⟨p,hp,(read p).mp h⟩

variable (M : Structure.{u}) in
set_predicate Disagrees_d / disagrees_m (ω f n p) in M :=
  ⟪∃ i ∈ ω, n ∈ i ∧ ∃ x y, entry_sat_l(i,x,f) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(y,x) ∧ fixes_sat_l(p,i,y)⟫

/-- At a fork strictly past n at least one of the two digits differs
from the value of the old function. The cone is a condition in both orders. -/
theoremₛ disagrees (hw : M.IsOmega ω) (pos : ord) (gen : Generic_d M A T A G)
    (hf : M.IsSetFunctionFromTo pairs f ω ω) (hn : M.mem n ω) :
    ∃ p, G p ∧ Disagrees_d M ω f n p := by
  let η := (((Definable.nilEnv ω).push ω).push f).push n
  let φ : UnarySchema 3 := { code := closedₛ disagrees_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p : φ.denote η p ↔ Disagrees_d M ω f n p :=
    readₛ disagrees_sat_l M Z.1 (η.push p) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨p,hp,h⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    have h := ((pos.cond p).mp hp).1
    obtain_dep ⟨o,ho,_⟩ := h.2.2.2.1
    obtain_dep ⟨j,jn,hj⟩ := hw.1.2 n hn
    obtain_dep ⟨s,hs,len,_⟩ := through Z hw h ho hj
    obtain_dep ⟨t,ht,st,fork⟩ := h.2.2.2.2 s hs
    obtain_dep ⟨i,hi,ft⟩ := (h.2.1 t).mp (h.2.2.1.1 t ht)
    have ni := shorter Z len (length Z hw hi ft) st n jn.predecessor_mem
    obtain_dep ⟨x,_,ix⟩ := hf.2.2 i hi
    obtain_dep ⟨a,c,_,ca,bc⟩ := h.1
    obtain_dep ⟨y,hy,ne⟩ : ∃ y, M.mem y B ∧ y ≠ x := by
      by_cases eq : c = x
      · subst x
        exact ⟨a,(bc a).mpr (.inl ca.predecessor_mem),
          fun e => KP.mem_irrefl_d kp c (e ▸ ca.predecessor_mem)⟩
      exact ⟨c,bc.predecessor_mem,eq⟩
    obtain_dep ⟨u,hu,_,k,last⟩ := fork y hy
    have eq := last.prefix_sequence.length_unique Z.1
      (show M.IsFiniteSequenceOfLength pairs ω t i from ⟨hi,length Z hw hi ft⟩)
    subst k
    obtain_dep ⟨q,hq,qp,fix⟩ := fixes Z hw pos hp hu last.last_value
    exact ⟨q,hq,qp,(read q).mpr ⟨i,hi,ni,x,y,ix,ne,fix⟩⟩)
  exact ⟨p,hp,(read p).mp h⟩

/-- The generic branch, read in any later model containing the factor
filter, differs infinitely often from each earlier Baire real. -/
theoremₛ fresh {N : Structure.{u}} (z : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : ord) (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {H} (sub : N.MemberSubset H (e A))
    (gen : Generic_d M A T A (fun q => N.mem (e q) H)) :
    ∃ g, N.IsSetFunctionFromTo (pairing z) g (e ω) (e ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω → ∀ n, N.mem n (e ω) →
        ∃ i, N.mem i (e ω) ∧ N.mem n i ∧ ∃ x y,
          Entry_d N i x (e f) ∧ Entry_d N i y g ∧ y ≠ x := by
  obtain_dep ⟨g,fn,law⟩ := possible_branch Z z e inj all sub gen
    (fun _ hi => decides Z hw pos gen hi)
    (fun _ hp _ hi => reaches Z hw pos hp hi)
    (fun r p rp => ((pos.edge r p).mp rp).2.2)
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  refine ⟨g,fn,?_⟩
  intro f hf u hu
  obtain ⟨n,hn,rfl⟩ := (all ω u).mp hu
  obtain_dep ⟨p,hp,i,hi,ni,x,y,ix,ne,fix⟩ := disagrees Z hw pos gen hf hn
  obtain_dep ⟨v,hv,iv⟩ := fn.2.2 (e i) (mem.mpr hi)
  obtain_dep ⟨s,hs,sv⟩ := law _ _ iv _ hp
  obtain ⟨t,ht,rfl⟩ := (all p s).mp hs
  obtain ⟨a,_,rfl⟩ := (all ω v).mp hv
  have eq := fix t ht a ((edge i a t).mpr sv)
  exact ⟨e i,mem.mpr hi,mem.mpr ni,e x,e a,(edge i x f).mp ix,iv,fun h => ne (eq.symm.trans (inj h))⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
