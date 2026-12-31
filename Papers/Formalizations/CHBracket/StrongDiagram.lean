import Formalizations.CHBracket.StrongAlternatives
import Formalizations.CHBracket.CohenStep

/-!
# The two paths agree over the ground

The direct forcing and the iterated forcing give isomorphic models
over the original ground. Each embedding preserves membership,
has transitive range and accounts for every internal ordinal.
External well-foundedness of the ground is not assumed.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

/-- A forcing extension up to isomorphism over the given copy of the ground. -/
structure OverGround (M N : Structure.{1}) (e : M.Domain → N.Domain) : Prop where
  inj : Function.Injective e
  full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y
  ordinals : ∀ y, N.IsOrdinal y ↔ ∃ x, M.IsOrdinal x ∧ e x = y
  forcing : ∃ z : M.Models ZF, ∃ B R g, Cond_order_d M B R B ∧ Generic_d M B R B g ∧
    Miso_over_d (extension_l M z B R B g) N (Gval_d M B R B g) (fun a y => e a = y)

namespace OverGround
variable {N Y : Structure.{1}} {e : M.Domain → N.Domain} {j : N.Domain → Y.Domain}

theorem mem (h : OverGround M N e) {x a} : N.mem (e x) (e a) ↔ M.mem x a :=
  image_member_l e h.inj h.full

theorem checked (z : M.Models ZF) {B R : M.Domain} (order : Cond_order_d M B R B)
    {g : M.Domain → Prop} (gen : Generic_d M B R B g) :
    ∃ e : M.Domain → (extension_l M z B R B g).Domain,
      OverGround M (extension_l M z B R B g) e ∧
      ∀ a y, Gval_d M B R B g a y ↔ e a = y := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨f,c,t,u,v⟩ := check_map_ordinals_l order z gen hb
  have q := gval_check_map_l order z gen hb f c
  exact ⟨f,⟨u,t,v,z,B,R,g,order,gen,id,fun _ _ => Iff.rfl,Function.injective_id,
    Function.surjective_id,q⟩,q⟩

theorem compose (h : OverGround M N e) (k : OverGround N Y j)
    (z : M.Models ZF) {B R : M.Domain} (order : Cond_order_d M B R B)
    {g : M.Domain → Prop} (gen : Generic_d M B R B g)
    (iso : Miso_over_d (extension_l M z B R B g) Y (Gval_d M B R B g)
      (fun a y => j (e a) = y)) : OverGround M Y (j ∘ e) := by
  refine ⟨k.inj.comp h.inj,?_,?_,z,B,R,g,order,gen,iso⟩
  · intro a y
    refine (k.full _ _).trans ⟨?_,?_⟩
    · rintro ⟨b,t,rfl⟩
      obtain ⟨x,u,rfl⟩ := (h.full _ _).mp t
      exact ⟨x,u,rfl⟩
    rintro ⟨x,u,rfl⟩
    exact ⟨e x,h.mem.mpr u,rfl⟩
  intro y
  refine (k.ordinals _).trans ⟨?_,?_⟩
  · rintro ⟨b,t,rfl⟩
    obtain ⟨x,u,rfl⟩ := (h.ordinals _).mp t
    exact ⟨x,u,rfl⟩
  rintro ⟨x,u,rfl⟩
  exact ⟨e x,(h.ordinals _).mpr ⟨x,u,rfl⟩,rfl⟩

end OverGround

def Diagram (G : Structure.{1}) :=
  ∃ N Y : Structure.{1}, Enumerated N ∧ Enumerated Y ∧
    GenericExtension G N ∧ N.Models negative ∧ GenericExtension N Y ∧ Y.Models positive ∧
    ∃ (e : G.Domain → N.Domain) (j : N.Domain → Y.Domain),
      OverGround G N e ∧ OverGround N Y j ∧ OverGround G Y (j ∘ e)

theorem diagram (h : M.Models strongTheory) (count : Enumerated M) : Diagram M := by
  obtain ⟨A,s⟩ := Mixed.strong_of_model h count
  obtain ⟨C,D,⟨r⟩⟩ := A.append
  obtain ⟨p,hp⟩ := r.step.ne
  obtain ⟨f,t⟩ := count
  have z := ZFC.models_zf_l A.P.z
  obtain ⟨V,v,_⟩ := internal_generic_l r.step.result f t hp
    (fun a => KP.mem_irrefl_d (ZF.modelsKP z) C (a ▸ hp))
  obtain ⟨gen,n,e,chk,Q,L,H,g,O,y,iso⟩ := r.factor v
  let U := First_generic_d M A.D A.V V
  let N := A.P.ext A.D A.V U
  let Y := extension_l N (ZFC.models_zf_l n) Q L Q H
  have i : GenericExtension M N := ⟨z,A.D,A.V,U,r.step.order,gen,rfl⟩
  have k : GenericExtension N Y := ⟨ZFC.models_zf_l n,Q,L,H,O,g,rfl⟩
  have enum := enumerated_extension A.count i
  obtain ⟨e',a,q⟩ := OverGround.checked z r.step.order gen
  have eq : e' = e := by
    funext x
    exact (q x (e x)).mp ((gval_check_map_l r.step.order z gen (A.P.base A.last gen) e chk x _).mpr rfl)
  subst e'
  obtain ⟨j,b,d⟩ := OverGround.checked (ZFC.models_zf_l n) O g
  refine ⟨N,Y,enum,enumerated_extension enum k,i,A.all_negative s _ gen,k,y,e,j,a,b,
    a.compose b z r.step.result v ?_⟩
  obtain ⟨l,mem,inj,sur,over⟩ := iso
  exact ⟨l,mem,inj,sur,fun x m => (over x m).trans (d (e x) (l m))⟩

theorem relative_diagram (h : Consistent strongTheory) :
    ∃ G : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧ Diagram G := by
  obtain ⟨G,k,u⟩ := ground (.inr (.zf .extensionality)) h
  exact ⟨G,u,k,diagram k u⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
