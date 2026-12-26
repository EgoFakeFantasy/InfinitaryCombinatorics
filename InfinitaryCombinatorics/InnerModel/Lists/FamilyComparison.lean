import InfinitaryCombinatorics.InnerModel.SizeComparison
import InfinitaryCombinatorics.InnerModel.SquareReflection
import InfinitaryCombinatorics.InnerModel.Lists.Weak

/-! # Comparing the graph of a sequence of families

The ambient power set may be larger. Only membership in the two
successive power sets for objects from the smaller model is absolute.
For sizes of arbitrary rows, the reverse direction additionally uses
the correct Hartogs number and choice in the smaller model.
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

theoremₛ limits_image (ot : M.IsOrdinal t) (lim : Limits t S) :
    Limits (e t) (e S) := by
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  have h := (KP.kp_ord_image_l k l e inj full).mp ot
  intro z
  constructor
  · intro zs
    obtain_dep ⟨x, xs, rfl⟩ := (full S z).mp zs
    have r := (lim x).mp xs
    exact (limit_iff h (mem.mpr r.1)).mpr
      ((KP.kp_limit_image_l k l e inj full).mp ((limit_iff ot r.1).mp r))
  · intro za
    obtain_dep ⟨x, xt, rfl⟩ := (full t z).mp za.1
    exact mem.mpr ((lim x).mpr ((limit_iff ot xt).mpr
      ((KP.kp_limit_image_l k l e inj full).mpr ((limit_iff h za.1).mp za))))

omit Z W in
theoremₛ family_mem_iff {P Q : M.Domain} {R U : N.Domain}
    (p : M.IsPowerSetOf P t) (q : M.IsPowerSetOf Q P)
    (r : N.IsPowerSetOf R (e t)) (s : N.IsPowerSetOf U R) (b : M.Domain) :
    M.mem b Q ↔ N.mem (e b) U := by
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  rw [q, s]
  constructor
  · intro sub z zb
    obtain_dep ⟨x, xb, rfl⟩ := (full b _).mp zb
    apply (r _).mpr
    intro y yx
    obtain_dep ⟨w, wx, rfl⟩ := (full x _).mp yx
    exact mem.mpr (((p x).mp (sub x xb)) w wx)
  · intro sub x xb
    exact (p x).mpr fun w wx => mem.mp (((r _).mp (sub _ (mem.mpr xb))) _ (mem.mpr wx))

theoremₛ family_fn_iff {P Q : M.Domain} {R U : N.Domain}
    (p : M.IsPowerSetOf P t) (q : M.IsPowerSetOf Q P)
    (r : N.IsPowerSetOf R (e t)) (s : N.IsPowerSetOf U R) :
    Fn0_d S Q F ↔ Fn0_d (e S) U (e F) := by
  have mem {x y} := KP.kp_mem_image_l e inj full (x := x) (a := y)
  have cod := family_mem_iff e inj full p q r s
  constructor
  · intro fn
    have f := KP.kp_function_from_to_image_l k l e inj full (fn0_function_l k fn)
    apply (fn0_of_function_l l f).mono_target_l
    intro y yq
    obtain_dep ⟨x,xq,rfl⟩ := (full Q y).mp yq
    exact (cod x).mp xq
  intro fn
  have ee {x y} := transportEntry k l e inj full x y F
  refine ⟨?_,?_,?_⟩
  · intro z zf
    obtain_dep ⟨x,xs,y,yu,pair⟩ := fn.1 _ (mem.mpr zf)
    obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_kpair_pull_l k W.1 e inj full pair
    exact ⟨i,mem.mp xs,j,(cod j).mpr yu,ij⟩
  · intro i is'
    obtain_dep ⟨y,yu,iy⟩ := fn.2.1 _ (mem.mpr is')
    obtain_dep ⟨x,j,xj,xi,rfl⟩ := image_entry_pull_l k W.1 e inj full iy
    have eq := inj xi
    subst x
    exact ⟨j,(cod j).mpr yu,xj⟩
  · intro x _ y _ z _ xy xz
    exact inj ((fn0_function_l l fn).1.2 _ _ _ (ee.mp xy) (ee.mp xz))

end InfinitaryCombinatorics.DoddJensen.Guessing
