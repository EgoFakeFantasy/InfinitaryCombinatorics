import BoundPrediction
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Prediction in a genuine quotient over a generic of a prefix. -/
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

section Images
variable {P : Structure.{u}} (z : P.Models ZFC) (e : M.Domain → P.Domain)
    (inj : Function.Injective e) (all : ∀ a y, P.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include all in
theorem mark_image (m : Mark_d M H i x p) : Mark_d P (e H) (e i) (e x) (e p) := by
  obtain_dep ⟨a,pair,b,edge,mem⟩ := m
  exact ⟨e a,image_kpair_l e all pair,e b,image_kpair_l e all edge,(all _ _).mpr ⟨b,mem,rfl⟩⟩

include Z z inj all in
theorem mark_pull {u v} (m : Mark_d P (e H) u v (e p)) :
    ∃ i x, Mark_d M H i x p ∧ e i = u ∧ e x = v := by
  obtain_dep ⟨a,pair,entry⟩ := m
  obtain_dep ⟨r,q,rq,ra,eq⟩ := image_entry_pull_l kp z.1 e inj all entry
  obtain_dep ⟨i,x,ix,iu,xv⟩ := image_kpair_pull_l kp z.1 e inj all (ra.symm ▸ pair)
  exact ⟨i,x,⟨r,ix,inj eq ▸ rq⟩,iu,xv⟩

include Z z inj all in
theorem hit_pull (hit : Hit_d P (e H) (e n) (e p) (e g)) : Hit_d M H n p g := by
  intro i hi
  obtain_dep ⟨v,y,iy,vy,m⟩ := hit (e i) ((image_member_l e inj all).mpr hi)
  obtain_dep ⟨j,x,jx,ji,xv⟩ := mark_pull Z z e inj all m
  obtain_dep ⟨a,b,ab,ai,by'⟩ := image_entry_pull_l kp z.1 e inj all iy
  have xy : M.mem x b := (image_member_l e inj all).mp (xv.symm ▸ by'.symm ▸ vy)
  exact ⟨x,b,inj ai ▸ ab,xy,inj ji ▸ jx⟩
end Images

/-- Keep exactly the old entries on the active conditions. Density of
each coordinate passes to the quotient by complete projection. -/
theoremₛ quotient_table (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (T : Table M ω D V H) :
    ∃ Q : (later).Domain, (∀ y, y ∈ Q ↔ ∃ p, Active M B D V U p ∧ e p = y) ∧
      Table (later) (e ω) Q (e V) (e H) := by
  obtain_dep ⟨Q,active⟩ := carrier Z row gen e chk all inj D V
  have ez := preserves_zfc_l row.order Z gen
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  refine ⟨Q,active,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := (active u).mp hu
    exact (edge p p V).mp (O.refl p hp.1)
  · intro u v w hu hv hw uv vw
    obtain ⟨p,hp,rfl⟩ := (active u).mp hu
    obtain ⟨q,hq,rfl⟩ := (active v).mp hv
    obtain ⟨r,hr,rfl⟩ := (active w).mp hw
    exact (edge p r V).mp (O.trans p q r hp.1 hq.1 hr.1
      ((edge p q V).mpr uv) ((edge q r V).mpr vw))
  · intro u v hu hv vu i x m
    obtain ⟨p,hp,rfl⟩ := (active u).mp hu
    obtain ⟨q,hq,rfl⟩ := (active v).mp hv
    obtain ⟨j,y,jy,rfl,rfl⟩ := mark_pull Z ez e inj all m
    exact mark_image e all (T.down p q hp.1 hq.1 ((edge q p V).mpr vu) j y jy)
  intro u hu v hv
  obtain ⟨p,hp,rfl⟩ := (active u).mp hu
  obtain ⟨i,hi,rfl⟩ := (all ω v).mp hv
  obtainₛ E,law := ⟪r ∈ D | answers_sat_l(ω,H,i,r)⟫
  have nz r (h : M.mem r D) : r ≠ D := fun eq => KP.mem_irrefl_d kp D (eq ▸ h)
  have total : Dense_set_d M D V D E := by
    refine ⟨fun r h => ⟨((law r).mp h).1,nz r ((law r).mp h).1⟩,fun r hr _ => ?_⟩
    obtain_dep ⟨q,hq,qr,a⟩ := T.total r hr i hi
    exact ⟨q,⟨hq,nz q hq,qr⟩,(law q).mpr ⟨hq,a⟩⟩
  obtain_dep ⟨q,hq,qp,qe⟩ := RowQuotient.dense Z row O link gen total hp
  obtain_dep ⟨x,hx,m⟩ := ((law q).mp qe).2
  exact ⟨e q,(active _).mpr ⟨q,hq,rfl⟩,(edge q p V).mp qp,
    e x,(image_member_l e inj all).mpr hx,mark_image e all m⟩

theoremₛ predict_active (hw : M.IsOmega ω) (row : Row_stage_d M α B R b)
    (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U) (kept : atRow B R U)
    (T : Table M ω D V H) (hp : Active M B D V U p) :
    ∃ g, M.mem g W ∧ ∀ n, M.mem n ω →
      ∃ q, Active M B D V U q ∧ Entry_d M q p V ∧ Hit_d M H n q g := by
  obtain_dep ⟨t,ut⟩ := gen.inhabited
  have ub := gen.upward t b ut row.base (row.top t (gen.proper t ut).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen ub
  have ez := preserves_zfc_l row.order Z gen
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e ω))
  obtain_dep ⟨Q,active,table⟩ := quotient_table Z row O link gen e chk all inj T
  have cof := (checked_iff Z row.base ez e chk).mp kept
  obtain_dep ⟨u,hu,initial⟩ := predict ez nat table cof ((active _).mpr ⟨p,hp,rfl⟩)
  obtain ⟨g,hg,rfl⟩ := (all W u).mp hu
  refine ⟨g,hg,fun n hn => ?_⟩
  obtain_dep ⟨v,hv,vp,hit⟩ := initial _ ((image_member_l e inj all).mpr hn)
  obtain ⟨q,hq,rfl⟩ := (active v).mp hv
  exact ⟨q,hq,(image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 _ _ _).mpr vp,
    hit_pull Z ez e inj all hit⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
