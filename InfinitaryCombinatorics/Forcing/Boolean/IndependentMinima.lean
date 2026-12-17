import InfinitaryCombinatorics.Forcing.Boolean.IndependentExtension
import InfinitaryCombinatorics.Forcing.Boolean.IterationBases
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! The internal reaping bound for independence and the case 𝔯 = 𝔠. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

omit Z hw in
private theorem cell_unique {p q X Y : M.Domain} (ext : Extensional M)
    (hx : Cell_d M w p q X) (hy : Cell_d M w p q Y) : X = Y := by
  apply ext.eq_of_same_members
  intro n
  exact ⟨fun h => (hy.2 n (hx.1 n h)).mpr ((hx.2 n (hx.1 n h)).mp h),
    fun h => (hx.2 n (hy.1 n h)).mpr ((hy.2 n (hy.1 n h)).mp h)⟩

/-- There are at most ν many cells of a free family of size at most ν.
The range is taken only on disjoint pairs, so every value is infinite. -/
theoremₛ cell_family {ν} (inf : M.IsInfiniteCardinal pairs w ν) (power : M.IsPowerSetOf P w)
    (small : M.CardinalLessOrEqual pairs F ν) (free : Free_d pairs w F) :
    ∃ A, M.CardinalLessOrEqual pairs A ν ∧
      (∀ x, M.mem x A → M.MemberSubset x w ∧ Large_d M w x) ∧
      ∀ s, (∀ x, M.mem x A → Cuts_d M w x s) → SplitCells_d pairs w F s := by
  obtain_dep ⟨T,part,cap⟩ := ZF.finite_family_space_l pairs zf hw inf small
  obtainₛ W, prod := ⟪T × T⟫ using pairs
  obtainₛ D, dom := ⟪t ∈ W | ∃ p q, kpair_sat_l(t,p,q) ∧ separate_sat_l(p,q)⟫
  have parts {t p q} (ht : M.mem t D) (pair : KPair_d M t p q) :
      FinitePart_d pairs w F p ∧ FinitePart_d pairs w F q ∧ Separate_d M p q := by
    obtain_dep ⟨tw,a,b,ab,sep⟩ := (dom t).mp ht
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ab
    obtain_dep ⟨a,ha,b,hb,h⟩ := (prod t).mp tw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair h
    exact ⟨(part _).mp ha,(part _).mp hb,sep⟩
  obtainₛ g, fn, read := ⟪t ∈ D ↦ x ∈ P | ∃ p q, kpair_sat_l(t,p,q) ∧ cell_sat_l(w,p,q,x)⟫ using pairs
  case total =>
    intro t ht
    obtain_dep ⟨_,p,q,pq,_⟩ := (dom t).mp ht
    obtain ⟨fp,fq,sep⟩ := parts ht pq
    obtain_dep ⟨x,hx,_⟩ := free.2 p q fp fq sep
    exact ⟨x,p,q,pq,hx⟩
  case unique =>
    rintro t _ x y ⟨p,q,pq,hx⟩ ⟨a,b,ab,hy⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pq ab
    exact cell_unique Z.1 hx hy
  case bound =>
    rintro _ x _ ⟨_,_,_,hx⟩
    exact (power x).mpr hx.1
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset D W from fun t ht => ((dom t).mp ht).1)
  obtain_dep ⟨j,hj⟩ := ZF.infinite_product_l pairs zf hw inf cap cap prod
  have bound := ZF.exists_compositionInjection zf pairs hi hj
  refine ⟨A,small_range Z inf.1.1 bound fn.1 fn.2.1 ran,fun x hx => ?_,?_⟩
  · obtain_dep ⟨t,tx⟩ := (ran x).mp hx
    obtain_dep ⟨ht,p,q,pq,cell⟩ := (read t x).mp tx
    obtain ⟨fp,fq,sep⟩ := parts ht pq
    obtain_dep ⟨y,hy,large⟩ := free.2 p q fp fq sep
    exact ⟨cell.1,cell_unique Z.1 hy cell ▸ large⟩
  intro s cut p q fp fq sep x cell
  obtain_dep ⟨t,pq⟩ := (pairs).total p q
  have td := (dom t).mpr ⟨(prod t).mpr ⟨p,(part p).mpr fp,q,(part q).mpr fq,pq⟩,p,q,pq,sep⟩
  exact cut x ((ran x).mpr ⟨t,(read t x).mpr ⟨td,p,q,pq,cell⟩⟩)

/-- Below the reaping number every free family admits one real splitting
all its cells. This includes finite families. -/
theoremₛ split_cells_below (power : M.IsPowerSetOf P w)
    (big : M.mem w c) (reap : ReapingAt_d pairs w c) {μ} (lt : M.mem μ c)
    (small : M.CardinalLessOrEqual pairs F μ) (free : Free_d pairs w F) :
    ∃ s, M.MemberSubset s w ∧ SplitCells_d pairs w F s := by
  obtain_dep ⟨ν,vc,inf,⟨g,hg⟩,_⟩ := ZF.common_cardinal_l pairs zf reap.1.1 big lt lt
  obtain_dep ⟨f,hf⟩ := small
  obtain_dep ⟨A,size,large,read⟩ := cell_family Z hw inf power
    (ZF.exists_compositionInjection zf pairs hf hg) free
  obtain_dep ⟨s,sub,cut⟩ := reap.2.2 ν vc A size large
  exact ⟨s,sub,read s cut⟩

theoremₛ indep_at (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs c P)
    (big : M.mem w c) (reap : ReapingAt_d pairs w c) : IndepAt_d pairs w c := by
  obtainₛ O, empty := ⟪∅[M]⟫
  have trivial : Free_d pairs w O := by
    refine ⟨fun x hx => (empty x hx).elim,fun p q hp hq _ =>
      ⟨w,⟨fun _ h => h,fun i hi => ?_⟩,fun n hn => ?_⟩⟩
    · exact ⟨fun _ => ⟨fun x hx => (empty x (hp.1 x hx)).elim,
        fun x hx => (empty x (hq.1 x hx)).elim⟩,fun _ => hi⟩
    exact ⟨n,hn,KP.mem_irrefl_d kp n,hn⟩
  obtain_dep ⟨A,_,sub,maximal⟩ := extend_free Z hw power trivial
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g,hg⟩ := size.2.symm zf pairs
  refine ⟨size.1,⟨A,ZF.exists_compositionInjection zf pairs hf hg.1,maximal⟩,?_⟩
  intro μ lt B cap large
  obtain_dep ⟨s,sw,cut⟩ := split_cells_below Z hw power big reap lt cap large.1
  exact large.2 s sw cut

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
