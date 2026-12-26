import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Images

/-! # Minimal hulls and partial commutation

Two inclusions are needed. In the forward direction the auxiliary
seeds may have extra points at the target, as happens after a shift.
The converse uses a preimage of every target seed.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

def Sends (M : Structure.{u}) (j A B : M.Domain) : Prop :=
  ∀ x, M.mem x A → ∃ y, M.mem y B ∧ Rd_entry_d x y j

def Hits (M : Structure.{u}) (j A B : M.Domain) : Prop :=
  ∀ y, M.mem y B → ∃ x, M.mem x A ∧ Rd_entry_d x y j

theoremₛ Sends.weaken (h : Sends M j A B) (sub : M.MemberSubset B V) : Sends M j A V := by
  intro x hx
  haveₛ⟨y,hy,r⟩ := h x hx
  exact ⟨y,sub _ hy,r⟩

theoremₛ Hits.weaken (h : Hits M j A B) (sub : M.MemberSubset A V) : Hits M j V B := by
  intro y hy
  haveₛ⟨x,hx,r⟩ := h y hy
  exact ⟨x,sub _ hx,r⟩

variable (f : Ra_delta_map_d k X Y j)
include f

theoremₛ to_hull (cx : Rd_closed_d X) (ff : M.IsSetFunctionFromTo I F Y Y)
    (cl : Ra_tclosed_d Y F W) (link : Ra_link_d j W G F)
    (least : ∀ V, Ra_tclosed_d X G V → (∀ x y, M.mem y W → Rd_entry_d x y j → M.mem x V) →
      M.MemberSubset U V) : Sends M j U W := by
  obtainₛ V,read := ⟪x ∈ X | ∃ y ∈ W, rd_entry0_sat_l(x,y,j)⟫
  have pre x : M.mem x V ↔ ∃ y, M.mem y W ∧ Rd_entry_d x y j :=
    (read x).trans ⟨And.right,fun ⟨y,yw,xy⟩ => ⟨f.inject.1.input_mem_of_pairMember xy,y,yw,xy⟩⟩
  have sub := least V (closed_preimage Z f cx ff cl link pre)
    (fun x y yw xy => (pre _).mpr ⟨y,yw,xy⟩)
  exact fun x xu => (pre _).mp (sub _ xu)

theoremₛ from_hull (fg : M.IsSetFunctionFromTo I G X X)
    (cl : Ra_tclosed_d X G U) (link : Ra_link_d j W G F) (toW : Sends M j U W)
    (least : ∀ V, Ra_tclosed_d Y F V → (∀ x y, M.mem x U → Rd_entry_d x y j → M.mem y V) →
      M.MemberSubset W V) : Hits M j U W := by
  obtainₛ V,read := ⟪y ∈ Y | ∃ x ∈ U, rd_entry0_sat_l(x,y,j)⟫
  have image y : M.mem y V ↔ ∃ x, M.mem x U ∧ Rd_entry_d x y j :=
    (read y).trans ⟨And.right,fun ⟨x,xu,xy⟩ => ⟨f.inject.1.output_mem_of_pairMember xy,x,xu,xy⟩⟩
  have sub : M.MemberSubset V W := by
    intro y yv
    haveₛ⟨x,xu,xy⟩ := (image y).mp yv
    haveₛ⟨z,zw,xz⟩ := toW x xu
    exact f.inject.1.1.2 x z y xz xy ▸ zw
  have rev := least V (closed_image Z f fg cl link sub image)
    (fun x y xu xy => (image _).mpr ⟨x,xu,xy⟩)
  exact fun y yw => (image _).mp (rev _ yw)

theoremₛ high_transport (cx : Rd_closed_d X)
    (fg : M.IsSetFunctionFromTo I G X X) (ff : M.IsSetFunctionFromTo I F Y Y)
    (u : Ra_thull_d X G i p p U) (v : Ra_thull_d Y F i q q V)
    (link : Ra_link_d j V G F) (fix : ∀ x, M.mem x i → Rd_entry_d x x j)
    (pq : Rd_entry_d p q j) : Sends M j U V ∧ Hits M j U V := by
  have push : Sends M j U V := by
    apply to_hull Z f cx ff v.2.2.2.1 link
    intro A cl ha
    exact u.2.2.2.2 A (fun x xi => ha x x (v.1 _ xi) (fix _ xi)) (ha p q v.2.1 pq)
      (ha p q v.2.1 pq) cl
  refine ⟨push,from_hull Z f fg u.2.2.2.1 link push ?_⟩
  intro A cl ha
  exact v.2.2.2.2 A (fun x xi => ha x x (u.1 _ xi) (fix _ xi)) (ha p q u.2.1 pq)
    (ha p q u.2.1 pq) cl

end InfinitaryCombinatorics.DoddJensen.Guessing
