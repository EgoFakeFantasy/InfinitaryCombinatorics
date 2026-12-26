import InfinitaryCombinatorics.InnerModel.Lists.FamilyComparison

/-! # Absoluteness of a particular weak-square graph

Clubs, shortness and coherence can be compared at the original
points. Transport the actual family at each limit, including all
possible rows of the same order type. The upward implication needs
neither choice nor agreement on the successor.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.System
open InfinitaryCombinatorics.Jensen.Thinning InfinitaryCombinatorics.Jensen.Width
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Ideal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
variable {a t F C b r d S B : M.Domain}
include Z W inj full

def WeakGraph (Z : M.Models ZF) (a t F : M.Domain) : Prop :=
  ∃ S, Limits t S ∧ Families Z a t S F

theoremₛ admissible_image (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (adm : Admissible a S F b C) :
    Admissible (e a) (e S) (e F) (e b) (e C) := by
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  obtain_dep ⟨d,r,le,rank⟩ := (short_iff_rank Z oa ob adm.1.1).mp adm.2.1
  refine ⟨club_iff.mpr ((oc_club_transfer_l e inj full b C).mpr (club_iff.mp adm.1)),
    short_of_rank W ?_ (transportRank Z W e inj full rank),?_⟩
  · intro z zd
    obtain_dep ⟨x,xd,rfl⟩ := (full d _).mp zd
    exact mem.mpr (le x xd)
  intro z acc
  obtain_dep ⟨x,xb,rfl⟩ := (full b _).mp acc.1
  have old := (acc_iff xb).mpr ((oc_acc_transfer_l e inj full C x).mp ((acc_iff acc.1).mp acc))
  obtain_dep ⟨xs,A,D,xa,da,cut⟩ := adm.2.2 x old
  refine ⟨mem.mpr xs,e A,e D,KP.kp_edge_image_l k l e inj full xa,mem.mpr da,fun y => ?_⟩
  constructor
  · intro yd
    obtain_dep ⟨u,ud,rfl⟩ := (full D _).mp yd
    have h := (cut u).mp ud
    exact ⟨mem.mpr h.1,mem.mpr h.2⟩
  · rintro ⟨yc,yx⟩
    obtain_dep ⟨u,uc,rfl⟩ := (full C _).mp yc
    exact mem.mpr ((cut u).mpr ⟨uc,mem.mp yx⟩)

theoremₛ admissible_reflect (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (adm : Admissible (e a) (e S) (e F) (e b) (e C)) :
    Admissible a S F b C := by
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  have cl := club_iff.mpr ((oc_club_transfer_l e inj full b C).mp (club_iff.mp adm.1))
  refine ⟨cl,reflectShort Z W e inj full oa ob cl.1 adm.2.1,?_⟩
  intro x acc
  have xa := (acc_iff (mem.mpr acc.1)).mpr
    ((oc_acc_transfer_l e inj full C x).mpr ((acc_iff acc.1).mp acc))
  obtain_dep ⟨xs,A,D,edge,da,cut⟩ := adm.2.2 _ xa
  obtain_dep ⟨i,j,ij,ix,rfl⟩ := image_entry_pull_l k W.1 e inj full edge
  have h := inj ix
  subst i
  obtain_dep ⟨u,uj,rfl⟩ := (full j _).mp da
  exact ⟨mem.mp xs,j,u,ij,uj,fun z =>
    mem.symm.trans ((cut (e z)).trans (and_congr mem mem))⟩

theoremₛ weakGraph_image (oa : M.IsOrdinal a) (ot : M.IsOrdinal t)
    (sys : WeakGraph Z a t F) : WeakGraph W (e a) (e t) (e F) := by
  obtain_dep ⟨S,lim,P,Q,p,q,fn,rows⟩ := sys
  let et := e t
  obtainₛ R,r := ⟪𝒫(et)⟫ via W
  obtainₛ U,s := ⟪𝒫(R)⟫ via W
  refine ⟨e S,limits_image Z W e inj full ot lim,R,U,r,s,
    (family_fn_iff Z W e inj full p q r s).mp fn,?_⟩
  intro y A edge
  obtain_dep ⟨b,B,rfl,rfl,ent⟩ :=
    KP.kp_edge_reflect_l k l e inj full (fn0_function_l k fn).1.1 edge
  obtain_dep ⟨⟨c,cb⟩,bd,good⟩ := rows b B ent
  refine ⟨⟨e c,(KP.kp_mem_image_l e inj full).mpr cb⟩,width_image Z W e inj full bd,?_⟩
  intro D db
  obtain_dep ⟨u,ub,rfl⟩ := (full B _).mp db
  exact admissible_image Z W e inj full oa (ot.mem ((lim b).mp (fn.bound_l ent).1).1) (good u ub)

theoremₛ weakGraph_reflect (oa : M.IsOrdinal a) (ot : M.IsOrdinal t)
    (widths : ∀ b B, Rd_entry_d b B F →
      N.CardinalLessOrEqual (pairs W) (e B) (e a) → M.CardinalLessOrEqual (pairs Z) B a) :
    WeakGraph W (e a) (e t) (e F) → WeakGraph Z a t F := by
  rintro ⟨T,tm,R,U,r,s,fn,rows⟩
  obtain_dep ⟨S,lim⟩ := limits Z t ot
  have up := limits_image Z W e inj full ot lim
  obtain rfl : e S = T := W.1.eq_of_same_members _ _ fun i => (up i).trans (tm i).symm
  obtainₛ P,p := ⟪𝒫(t)⟫ via Z
  obtainₛ Q,q := ⟪𝒫(P)⟫ via Z
  have f := (family_fn_iff Z W e inj full p q r s).mpr fn
  refine ⟨S,lim,P,Q,p,q,f,?_⟩
  intro b B edge
  obtain_dep ⟨⟨c,cb⟩,bd,good⟩ := rows _ _ (KP.kp_edge_image_l k l e inj full edge)
  obtain_dep ⟨u,ub,rfl⟩ := (full B _).mp cb
  refine ⟨⟨u,ub⟩,widths b B edge bd,?_⟩
  intro C hc
  exact admissible_reflect Z W e inj full oa (ot.mem ((lim b).mp (f.bound_l edge).1).1)
    (good _ ((KP.kp_mem_image_l e inj full).mpr hc))

theoremₛ weakGraph_iff_image (cm : M.Models ZFC) (oa : M.IsOrdinal a)
    (ht : M.IsHartogsNumber (pairs Z) t a) (hu : N.IsHartogsNumber (pairs W) (e t) (e a)) :
    WeakGraph Z a t F ↔ WeakGraph W (e a) (e t) (e F) := by
  refine ⟨weakGraph_image Z W e inj full oa ht.1,?_⟩
  exact weakGraph_reflect Z W e inj full oa ht.1
    (fun _ _ _ => (width_iff Z W e inj full cm ht hu).mpr)

end InfinitaryCombinatorics.DoddJensen.Guessing
