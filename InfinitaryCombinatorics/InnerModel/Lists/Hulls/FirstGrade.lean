import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ZeroInput

/-! # The first covering grade

Minimize in the object's own omega. A nonzero first grade gives the
two successive operations needed for the registered club construction.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (k : M.Models KP)

set_predicate CoversAt / coversAt_m (w X A L s β n) in M using k,k.1 :=
  ⟪∃ G H, Ra_grade_d(w,A,X,L,n,G,H) ∧ PlainFill(X,G,s,β)⟫

set_predicate GradedCover / gradedCover_m (w X A s β) in M using k,k.1 :=
  ⟪∃ g L n, Formula.satisfies_isOrdinal_iff(g) ∧ Ra_order_value_d(A,g,X,L) ∧
    CoversAt(w,X,A,L,s,β,n)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

variable {ν : M.Domain}

include C in
theoremₛ PlainFill.upper (hit : PlainFill (M := M) X F s β) (cl : Rd_closed_d X)
    (cx : M.mem χ X) (succ : M.SuccessorOf s χ) : UniformFill (M := M) X G F s μ β χ := by
  haveₛ⟨p,px,h⟩ := hit
  haveₛ⟨q,qx,tag⟩ := cl.pair_l k px cx
  refine ⟨q,qx,?_⟩
  rintro x xb D _ K ⟨U,u,h'⟩
  obtain ⟨pu,cu⟩ := u.2.2.2.1.2.1.unpair_l k u.2.1 tag
  apply h'.2.2.1 x
  apply h U u.2.2.2.1 _ pu x xb
  intro y ys
  rcases (succ _).mp ys with yc | eq
  · exact u.1 _ yc
  exact (Z.1.eq_of_same_members _ _ eq).symm ▸ cu

theoremₛ WindowSite.first_grade (site : WindowSite k w χ μ β s P X)
    (lev : Ra_level_d P X) (mx : M.mem μ X) (cut : Ra_cut_d P X A)
    (sc : M.SuccessorOf s χ) (sb : M.MemberSubset s β)
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (step : Ja_step_d P X T) (bd : M.MemberSubset β d)
    (cover : GradedCover k w X A s β) :
    (∃ L G, Ra_ordered_d A X L ∧ Ra_sw_flag_d k A X L G ∧ PlainFill (M := M) X G s β) ∨
      GradeBreak k w X A s μ β χ := by
  haveₛ⟨a,oa,lx⟩ := lev
  haveₛ⟨g,L,n,og,ord,G,H,grade,fill⟩ := cover
  have ordered : Ra_ordered_d A X L :=
    ⟨⟨a,oa,ja_value_trace_l K₀ oa lx cut⟩,g,og,ord⟩
  obtainₛ D,read := ⟪i ∈ w | CoversAt(w,X,A,L,s,β,i)⟫
  haveₛ⟨m,md,least⟩ := KP.mem_minimal_exists_d k
    ⟨n,(read _).mpr ⟨grade.unfold_l.1,G,H,grade,fill⟩⟩
  haveₛ⟨mw,F,S,high,hit⟩ := (read _).mp md
  rcases high.unfold_l.2.2 with zero | ⟨i,im,R,B,succ,low,_⟩
  · exact .inl ⟨L,F,ordered,zero.2,hit⟩
  have pair : AdjacentGrades k w P μ X A L i m R B F :=
    ⟨⟨a,oa,lx⟩,mx,cut,ordered,low,succ,S,high⟩
  have cx := ordered.trans_l Z μ mx χ (site.sm _ site.cs)
  refine .inr ⟨L,i,m,R,B,F,⟨⟨g,og,ord⟩,low,succ,S,high⟩,
    hit.upper C (ordered.closed_l Z).1 cx sc,?_⟩
  intro l empty h
  have prior := site.zero_input C pair sb cf wn ux it step bd empty h
  exact least i ((read _).mpr ⟨low.unfold_l.1,R,B,low,prior⟩) im

end InfinitaryCombinatorics.DoddJensen.Guessing
