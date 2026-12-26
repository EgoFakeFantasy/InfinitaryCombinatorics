import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Fit
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Uniform

/-! # Ordinal initial segments and exact traces on the simultaneous table

The numbering charts ensure transitivity below the target. At each
accumulation point the table accepts the actual cut at that very
point, without delaying its registration.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

structure WindowSite (k : M.Models KP) (w χ μ β s P X : M.Domain) : Prop where
  omega : M.IsOmega w
  wc : M.mem w χ
  cb : M.mem χ β
  bm : M.mem β μ
  regular : M.IsRegularCardinal (kp_pair_l k) μ
  filter : Oc_club_filter_d μ P
  ordinal : M.IsOrdinal s
  cs : M.mem χ s
  sm : M.MemberSubset s μ
  cut : RegularCut (M := M) X β
  charts : ∃ H J R, RegionCharts k χ μ H J R ∧ ContainsRows (M := M) χ μ J R β X

variable (site : WindowSite k w χ μ β s P X)
  (pair : AdjacentGrades k w P μ X A L n m G H F)
include site C

theoremₛ WindowSite.wm : M.mem w μ :=
  site.sm _ (site.ordinal.transitive _ site.cs _ site.wc)

theoremₛ WindowSite.ws : M.MemberSubset w s :=
  site.ordinal.transitive _ (site.ordinal.transitive _ site.cs _ site.wc)

theoremₛ WindowSite.down (tx : M.TransitiveSet X)
    (col : ClubCollapse k P μ X A U N B b j) (su : M.MemberSubset s U)
    (yb : M.mem y β) (yu : M.mem y U) : M.MemberSubset y U := by
  have fixed := col.fixed s site.ordinal.transitive su
  have low x (xc : M.mem x χ) := fixed _ (site.ordinal.transitive _ site.cs _ xc)
  have ob := site.cut.1.1
  rcases ob.compare_eq_l Z.1 site.cb yb with eq | lt | gt
  · subst y
    exact fun _ xc => su _ (site.ordinal.transitive _ site.cs _ xc)
  · haveₛ⟨_,_,_,rows,all⟩ := site.charts
    haveₛ⟨x,_,xy⟩ := col.onto.2 y yu
    have fix := (all.fixed Z rows col.emb (ja_value_trans_l K₀ col.level) tx
      low (fixed _ site.cs) ob yb lt xy).2
    exact fun _ h => col.onto.1.1.output_mem_of_pairMember (fix _ h)
  exact fun _ h => su _ (site.ordinal.transitive _ site.cs _ ((ob.mem site.cb).transitive _ gt _ h))

include pair
variable (anchors : ∀ K, Rd_closed_d K → M.mem p K → M.mem β K ∧ M.mem μ K)
include anchors

theoremₛ WindowSite.collapse (cd : Oc_club_d μ D) (u : WindowHull (M := M) X G F s D p l U) :
    M.mem β U ∧ ∃ N B b j, ClubCollapse k P μ X A U N B b j := by
  haveₛ⟨V,hi,lo⟩ := u
  obtain ⟨bu,mu⟩ := anchors U lo.2.2.2.1.2.1 (lo.2.2.1 _ hi.2.1)
  exact ⟨bu,pair.collapse Z site.omega ⟨V,hi,lo⟩ (site.wm C) site.regular site.filter (site.ws C) mu cd⟩

theoremₛ WindowSite.traces (data : WindowData k X G F s μ p i)
    (stable : StableTail (M := M) X G F s p i μ β D)
    (board : TraceBoard I χ μ P s A' Q)
    (oi : M.IsOrdinal i) (ic : M.MemberSubset i χ) (club : Oc_club_d β Y)
    (read : ∀ y, M.mem y Y ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y) :
    ListTraces I Q β Y := by
  intro ξ xb acc O xo
  haveₛ⟨l,li,U,u,seg⟩ := (read ξ).mp (club.1.2 _ xb acc)
  haveₛ⟨bu,N,B,b,j,col⟩ := site.collapse C pair anchors stable.1 u
  have ob := site.cut.1.1
  have cx : M.mem χ ξ := (seg _).mpr ⟨site.cb,by
    haveₛ⟨_,_,lo⟩ := u
    exact lo.1 _ site.cs⟩
  obtainₛ R,cut := ⟪x ∈ Y | x ∈ ξ⟫
  have row : WindowRow (M := M) X G F s D p β l ξ := ⟨U,u,seg⟩
  have proj := (stable.trace C data (oi.transitive _ li) (oi.mem li)
    (ob.transitive _ xb)).mp (row.trace Z oi li read cut)
  exact ⟨R,col.accept Z site.omega (site.wm C) site.regular pair u site.cut site.cb bu
    site.ordinal site.cs site.sm (oi.mem li) (ic _ li) (ob.mem xb) seg
    ((board.2 _ _ xo).2.2 cx) proj,cut⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
