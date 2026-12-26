import InfinitaryCombinatorics.InnerModel.Guessing.Systems
import YesMetaZFC.Model.Forcing.Ground.Regularity

/-! # Bounded facts about the check embedding

The only data here are injectivity and the full member equation.
In particular there is no transitivity or external well-foundedness
condition. Later modules obtain this map from the check names.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v

structure Ground (M : Structure.{u}) (N : Structure.{v}) where
  val : M.Domain → N.Domain
  inj : Function.Injective val
  full : ∀ a y, N.mem y (val a) ↔ ∃ b, M.mem b a ∧ val b = y

namespace Ground
variable {M : Structure.{u}} {N : Structure.{v}}
variable (C : M.Models ZFC) (D : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "W" => ZFC.models_zf_l D
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
variable (j : Ground M N)
variable {a b w x y A X Y f : M.Domain}

theoremₛ mem : N.mem (j.val a) (j.val b) ↔ M.mem a b :=
  image_member_l j.val j.inj j.full

theoremₛ subset : N.MemberSubset (j.val a) (j.val b) ↔ M.MemberSubset a b :=
  image_subset_iff_l j.val j.inj j.full

include C D in
theoremₛ ordinal : M.IsOrdinal a ↔ N.IsOrdinal (j.val a) :=
  image_ordinal_kp_iff_l j.val j.inj j.full k l

include C D in
theoremₛ omega (hw : M.IsOmega w) : N.IsOmega (j.val w) :=
  image_omega_kp_l j.val j.inj j.full Z l hw

theoremₛ entry : M.PairMember I x y A ↔ N.PairMember J (j.val x) (j.val y) (j.val A) :=
  image_entry_iff_l j.val j.inj j.full (KP.exists_pair k) W.1 x y A

theoremₛ le (h : M.CardinalLessOrEqual I X Y) : N.CardinalLessOrEqual J (j.val X) (j.val Y) := by
  obtain_dep ⟨_,inj⟩ := h
  exact ⟨_,image_injection_l j.val j.inj j.full inj⟩

theoremₛ bijection (h : M.IsSetBijectionFromTo I f X Y) :
    N.IsSetBijectionFromTo J (j.val f) (j.val X) (j.val Y) := by
  refine ⟨image_injection_l j.val j.inj j.full h.1,?_⟩
  intro y m
  obtain_dep ⟨b,by',rfl⟩ := (j.full Y y).mp m
  obtain_dep ⟨a,ax,ab⟩ := h.2 b by'
  exact ⟨j.val a,j.mem.mpr ax,(j.entry C D).mp ab⟩

theoremₛ equi (h : M.Equinumerous I X Y) : N.Equinumerous J (j.val X) (j.val Y) := by
  obtain_dep ⟨f,bij⟩ := h
  exact ⟨j.val f,j.bijection C D bij⟩

theoremₛ cardinal_down (h : N.IsCardinal J (j.val X)) : M.IsCardinal I X := by
  refine ⟨(j.ordinal C D).mpr h.1,?_⟩
  intro a ax eq
  exact h.2 _ (j.mem.mpr ax) (j.equi C D eq)

theoremₛ acc (h : Oc_acc_d X a) : Oc_acc_d (j.val X) (j.val a) := by
  obtain_dep ⟨z,za,zx⟩ := h.1
  refine ⟨⟨j.val z,j.mem.mpr za,j.mem.mpr zx⟩,?_⟩
  intro y m
  obtain_dep ⟨b,ba,rfl⟩ := (j.full a y).mp m
  obtain_dep ⟨t,ta,bt,tx⟩ := h.2 b ba
  exact ⟨j.val t,j.mem.mpr ta,j.mem.mpr bt,j.mem.mpr tx⟩

theoremₛ rank (h : Or_subset_rank_d I X a f) :
    Or_subset_rank_d J (j.val X) (j.val a) (j.val f) := by
  refine ⟨(j.ordinal C D).mp h.1,j.bijection C D h.2.1,?_⟩
  intro x i xi y
  obtain_dep ⟨b,d,bd,rfl,rfl⟩ := (image_entries_l j.val j.full h.2.1.1.1.1.1 x i).mp xi
  constructor
  · intro yd
    obtain_dep ⟨c,cd,rfl⟩ := (j.full d y).mp yd
    obtain_dep ⟨v,vx,vb,vc⟩ := (h.2.2 b d bd c).mp cd
    exact ⟨j.val v,j.mem.mpr vx,j.mem.mpr vb,(j.entry C D).mp vc⟩
  rintro ⟨z,zx,zb,zy⟩
  obtain_dep ⟨v,c,vc,rfl,rfl⟩ := (image_entries_l j.val j.full h.2.1.1.1.1.1 z y).mp zy
  exact j.mem.mpr ((h.2.2 b d bd c).mpr ⟨v,j.mem.mp zx,j.mem.mp zb,vc⟩)

theoremₛ test (h : Test I b a X) : Test J (j.val b) (j.val a) (j.val X) := by
  obtain_dep ⟨f,r⟩ := h.2.2
  exact ⟨j.subset.mpr h.1,j.acc h.2.1,j.val f,j.rank C D r⟩

theoremₛ below (h : Below I X a) : Below J (j.val X) (j.val a) := by
  obtain_dep ⟨b,ba,le⟩ := h
  exact ⟨j.val b,j.mem.mpr ba,j.le C D le⟩

/-- Reflecting infinitude only uses the preservation of finite upper
bounds. It need not reflect arbitrary cardinal comparisons. -/
theoremₛ hit_down (hw : M.IsOmega w) (count : M.Equinumerous I Y w) {T : N.Domain}
    (sub : N.MemberSubset T (j.val Y)) (hit : Hit J (j.val w) T (j.val X)) :
    Hit I w Y X := by
  obtainₛ P, cap := ⟪x ∈ Y | x ∈ X⟫ via Z
  have py : M.MemberSubset P Y := fun x m => ((cap x).mp m).1
  have px : M.MemberSubset P X := fun x m => ((cap x).mp m).2
  refine hit_of_piece C (equi_le C count) px py ?_
  apply Classical.byContradiction
  intro no
  have small := (below_iff_not_le C (ZF.omega_cardinal_l I Z hw)).mpr no
  obtain_dep ⟨Q,cut,eq⟩ := hit
  have qp : N.MemberSubset Q (j.val P) := by
    intro x m
    obtain ⟨xt,xx⟩ := (cut x).mp m
    obtain_dep ⟨a,ay,rfl⟩ := (j.full Y x).mp (sub x xt)
    exact j.mem.mpr ((cap a).mpr ⟨ay,j.mem.mp xx⟩)
  exact (below_iff_not_le D (ZF.omega_cardinal_l J W (j.omega C D hw))).mp (j.below C D small)
    (transLE D (equi_le D (eq.symm W J)) (subset_le D qp))

end Ground
end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
