import BoundOptions

/-! Absoluteness of finite predictions, including every compatible old condition at the next cut. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

variable {P : Structure.{u}} (z : P.Models ZFC) (e : M.Domain → P.Domain)
    (inj : Function.Injective e) (all : ∀ a y, P.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include Z z inj all

theorem hit_iff : Hit_d P (e H) (e n) (e p) (e g) ↔ Hit_d M H n p g := by
  refine ⟨hit_pull Z z e inj all,?_⟩
  intro hit u hu
  obtain ⟨i,hi,rfl⟩ := (all n u).mp hu
  obtain_dep ⟨x,y,iy,xy,m⟩ := hit i hi
  exact ⟨e x,e y,(image_entry_iff_l e inj all (KP.exists_pair kp) z.1 _ _ _).mp iy,
    (image_member_l e inj all).mpr xy,mark_image e all m⟩

theorem compat_iff : Cmp_d P (e D) (e V) (e D) (e p) (e q) ↔ Cmp_d M D V D p q := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  constructor
  · rintro ⟨u,hu,uq⟩
    obtain ⟨r,hr,rfl⟩ := (all D u).mp hu.1
    exact ⟨r,⟨hr,fun eq => KP.mem_irrefl_d kp D (eq ▸ hr),(edge r p V).mpr hu.2.2⟩,
      (edge r q V).mpr uq⟩
  rintro ⟨r,hr,rq⟩
  exact ⟨e r,⟨(image_member_l e inj all).mpr hr.1,fun h => hr.2.1 (inj h),
    (edge r p V).mp hr.2.2⟩,(edge r q V).mp rq⟩

theorem live_iff :
    Live_d P (e ω) (e C) (e D) (e V) (e H) (e p) (e f) ↔ Live_d M ω C D V H p f := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  have mem {a b} : P.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  constructor
  · intro live t ht cmp k hk
    obtain_dep ⟨u,hu,up,ut,hit⟩ := live _ (mem.mpr ht)
      ((compat_iff Z z e inj all).mpr cmp) _ (mem.mpr hk)
    obtain ⟨r,hr,rfl⟩ := (all D u).mp hu
    exact ⟨r,hr,(edge r p V).mpr up,(edge r t V).mpr ut,hit_pull Z z e inj all hit⟩
  intro live t ht cmp k hk
  obtain ⟨a,ha,rfl⟩ := (all C t).mp ht
  obtain ⟨l,hl,rfl⟩ := (all ω k).mp hk
  obtain_dep ⟨r,hr,rp,ra,hit⟩ := live a ha ((compat_iff Z z e inj all).mp cmp) l hl
  exact ⟨e r,mem.mpr hr,(edge r p V).mp rp,(edge r a V).mp ra,(hit_iff Z z e inj all).mpr hit⟩

theorem agrees_iff : Agrees_d P (e k) (e g) (e f) ↔ Agrees_d M k g f := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  constructor
  · exact fun a i hi x ix => (edge i x f).mpr (a _ ((image_member_l e inj all).mpr hi) _ ((edge i x g).mp ix))
  intro a u hu v uv
  obtain ⟨i,hi,rfl⟩ := (all k u).mp hu
  obtain_dep ⟨j,x,jx,ji,xv⟩ := image_entry_pull_l kp z.1 e inj all uv
  exact xv ▸ (edge i x f).mp (a i hi x (inj ji ▸ jx))

theorem option_iff :
    Option_d P (e ω) (e C) (e D) (e V) (e H) (e W) (e q) (e g) (e k) (e r) (e f) ↔
      Option_d M ω C D V H W q g k r f := by
  have mem {a b} : P.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  exact and_congr mem (and_congr mem (and_congr
    (image_entry_iff_l e inj all (KP.exists_pair kp) z.1 _ _ _).symm
    (and_congr (hit_iff Z z e inj all)
      (and_congr (agrees_iff Z z e inj all) (live_iff Z z e inj all)))))

end Bounding
end InfinitaryCombinatorics.CountableSupport
