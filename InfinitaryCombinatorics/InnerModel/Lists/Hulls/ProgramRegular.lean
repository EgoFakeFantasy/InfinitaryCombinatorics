import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ProgramInduction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredOperations

/-! # Regularity passes to the measured successor

Curry the test for a partial graph and take the least positive answer.
Whenever the graph is defined, uniqueness identifies that answer. A
single controlled hull would otherwise cover the entire target cut.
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

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable (env : ProgramCase k w χ μ β s P X Y) (dst : Ra_measured_m k w μ P X Y O)
include env dst

theoremₛ ProgramCase.lookup (qy : M.mem q Y)
    (one : ∀ x y z, Rd_entry_d x y q → Rd_entry_d x z q → y = z) :
    ∃ m H p, Rd_entry_d m H O ∧ M.mem p X ∧
      ∀ U, Ra_tclosed_d X H U → M.mem p U →
        ∀ x, M.mem x U → ∀ y, M.mem y X → Rd_entry_d x y q → M.mem y U := by
  have base := dst.base_l Z
  haveₛ⟨n,F,nf,p,px,read⟩ := dst.eliminate_l Z (fun _ ap => ((env.site.filter _).mp ap).1) qy
  haveₛ⟨G,ng,curry⟩ := dst.curry_l Z nf
  haveₛ⟨m,nm,mw⟩ := dst.omega.1.2 n (dst.ops.bound_l nf).1
  haveₛ⟨H,mh,test⟩ := dst.minimum_l Z ng mw nm.predecessor_mem
  refine ⟨m,H,p,mh,px,?_⟩
  intro U cl pu x xu y yx xy
  have xx := cl.1 x xu
  haveₛ⟨a,au,pa⟩ := cl.2.1.pair_l k pu xu
  have ax := cl.1 a au
  have pred z (zx : M.mem z X) : Ra_pos_d X G a z ↔ Rd_entry_d x z q := by
    haveₛ⟨b,bx,tag⟩ := base.closed.pair_l k xx zx
    refine (curry ax bx pa tag).trans ((read b bx).trans ?_)
    exact ⟨fun bq => ⟨b,tag,bq⟩,fun ⟨c,h,cq⟩ => kpair_unique_l M Z.1 h tag ▸ cq⟩
  haveₛ⟨z,zx,win⟩ := (ra_win_iff_l Z (dst.well_l Z)).mpr ⟨y,yx,(pred y yx).mpr xy⟩
  obtain rfl := one x y z xy ((pred z zx).mp win.1)
  haveₛ⟨v,_,av⟩ := test.1.2.1 a ax
  have ans : Ra_answer_d X v (Ra_win_d X dst.L G a) := test.2 a v av
  exact cl.2.1.of_singleton_l (cl.2.2 a au v av)
    (ans.success_l (fun _ _ => Ra_win_d.unique_l k (dst.well_l Z)) yx win)

theoremₛ ProgramCase.regular (miss : ¬ PlainFill (M := M) X dst.G s β) :
    RegularCut (M := M) Y β := by
  have lim := env.site.cut.1
  have bx := (dst.base_l Z).trans β ((dst.base_l Z).trans _ env.top β env.site.bm)
  refine ⟨lim,?_⟩
  intro i ib q qy one
  haveₛ⟨m,H,p,mh,px,lookup⟩ := env.lookup C dst qy
    (fun x y z xy xz => Z.1.eq_of_same_members _ _ (one x y z xy xz))
  haveₛ⟨R,good,strong,_⟩ := env.control C dst miss mh
  haveₛ⟨a,ax,tag⟩ := (dst.base_l Z).closed.pair_l k px (bx _ ib)
  apply Classical.byContradiction
  intro escape
  apply good.2.2.2.2
  refine ⟨a,ax,?_⟩
  intro U cl su au z zb
  obtain ⟨pu,iu⟩ := cl.2.1.unpair_l k au tag
  have down y (yb : M.mem y β) (yu : M.mem y U) := env.down C dst good.2.2.1 cl su yb yu
  apply Classical.byContradiction
  intro out
  apply escape
  refine ⟨z,zb,?_⟩
  intro x xi y yb xy
  have yu := lookup U (strong U cl) pu x (down i ib iu _ xi) y (bx _ yb) xy
  rcases lim.1.compare_eq_l Z.1 yb zb with eq | yz | zy
  · exact (out (eq ▸ yu)).elim
  · exact yz
  exact (out (down y yb yu _ zy)).elim

end InfinitaryCombinatorics.DoddJensen.Guessing
