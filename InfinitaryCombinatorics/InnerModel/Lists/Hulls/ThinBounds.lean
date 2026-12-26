import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinGraph
import InfinitaryCombinatorics.InnerModel.Lists.RegularCuts

/-! # Internal size bounds the intersection with a regular cut

The inverse graph is built in the level, so regularity is applied to an
internal graph. 层内编号的逆图仍在层内，故正则截点控制所有低输出。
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
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
  (cx : M.mem χ X)
include Z oa lx cx

omit cx in
theoremₛ bounded_small (cb : M.mem χ β) (cut : RegularCut (M := M) X β)
    (small : Ra_small_d k χ X D) :
    ∃ b, M.mem b β ∧ ∀ x, M.mem x D → M.mem x β → M.mem x b := by
  haveₛ⟨dx,f,fx,inj⟩ := small
  haveₛ⟨R,rx,ran⟩ := (ja_value_closed_l K₀ oa lx).1.exists_l k .range fx fx fx
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (y x R) ⟪⌜rd_entry0_m⌝ₚ(x,y,R)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let e : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat x y : φ.denote e x y ↔ Rd_entry_d x y f := readₛ rd_entry0_sat_l Z.1 ..
  haveₛ⟨g,gx,fn,read⟩ := ja_uniform_l Z oa lx rx dx φ e (fun _ => fx) (by
    intro y yr
    haveₛ⟨x,xy⟩ := (ran y).mp yr
    exact ⟨x,inj.1.input_mem_of_pairMember xy,(sat x y).mpr xy⟩)
  haveₛ⟨b,bb,bound⟩ := cut.2 χ cb g gx (by
    intro i x y ix iy
    obtain rfl := (fn0_function_l k fn).1.2 i x y ix iy
    exact fun _ => Iff.rfl)
  refine ⟨b,bb,?_⟩
  intro x xd xb
  haveₛ⟨y,yc,xy⟩ := inj.1.2.2 x xd
  haveₛ⟨z,_,yz⟩ := fn.2.1 y ((ran y).mpr ⟨x,xy⟩)
  obtain rfl := inj.2 z x y ((sat z y).mp (read y z yz)) xy
  exact bound y yc z xb yz

variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal χ)
include hw lim

theoremₛ small_adjoin (small : Ra_small_d k χ X D) (xx : M.mem x X) :
    ∃ R, Ra_small_d k χ X R ∧ M.MemberSubset D R ∧ M.mem x R := by
  haveₛ⟨z,zc⟩ := lim.2.1
  haveₛ⟨S,one,q⟩ := ra_small_single_l Z oa lx cx zc xx
  haveₛ⟨R,un,r⟩ := small.union_l via [q]
  exact ⟨R,r,fun y yd => (un y).mpr (.inl yd),(un x).mpr (.inr ((one x).mpr rfl))⟩

theoremₛ small_expand (small : Ra_small_d k χ X D) :
    ∃ R, Ra_small_d k χ X R ∧ M.MemberSubset D R ∧ ∀ y, Rd_value_d D y → M.mem y R := by
  haveₛ⟨R,r,step⟩ := small.step_l via []
  exact ⟨R,r,fun x xd => (step x).mpr (.inl xd),
    fun y val => (step y).mpr (.inr (.inl val))⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
