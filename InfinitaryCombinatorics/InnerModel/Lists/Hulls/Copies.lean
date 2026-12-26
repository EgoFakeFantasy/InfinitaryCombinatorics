import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Resistance
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveDegree

/-! # A first-order description of the inverse collapse

Quantifying over elementary embeddings is unnecessary. The membership
copy is unique by Mostowski collapse, hence it agrees with the inverse
collapse obtained from the elementary substructure.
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

variable (e : Extensional M) in
set_predicate InverseCopy / inverseCopy_m (U N j) in M using e :=
  ⟪Fn0_d(N,U,j) ∧ ∃ f, Fn0_d(U,N,f) ∧
    (∀ x y, rd_entry0_sat_l(y,x,f) ↔ rd_entry0_sat_l(x,y,j)) ∧
    ∀ x y a b, rd_entry0_sat_l(x,a,f) → rd_entry0_sat_l(y,b,f) → (x ∈ y ↔ a ∈ b)⟫

theoremₛ ClubCollapse.copy (col : ClubCollapse k P μ X A U N B b j) :
    InverseCopy (M := M) U N j := by
  have fn := fn0_of_function_l k col.onto.1.1
  haveₛ⟨f,g,rev⟩ := fn0_inverse_l k fn col.onto.1.2
    (fun y yu => (col.onto.2 y yu).imp fun _ a => a.2)
  refine ⟨fn,f,g,fun x y => rev y x,?_⟩
  haveₛ⟨_,_,_,_,sn,sx,m⟩ := col.emb
  intro x y a b xa yb
  exact ((m.s0_l I).mem_l k sn sx ((rev _ _).mp xa) ((rev _ _).mp yb)).symm

theoremₛ InverseCopy.map (copy : InverseCopy (M := M) U N j) :
    ∃ f, Mc_map_d U N f ∧ ∀ x y, Rd_entry_d x y j ↔ Rd_entry_d y x f := by
  haveₛ⟨g,f,h,rev,mem⟩ := copy
  refine ⟨f,⟨h,?_,mem⟩,fun x y => (rev x y).symm⟩
  intro x xn
  haveₛ⟨y,_,xy⟩ := g.2.1 x xn
  exact ⟨y,(rev x y).mpr xy⟩

include Z in
theoremₛ InverseCopy.unique (one : InverseCopy (M := M) U N j)
    (two : InverseCopy (M := M) U N' i) (tn : M.TransitiveSet N)
    (tn' : M.TransitiveSet N') : N = N' ∧ j = i := by
  haveₛ⟨f,a,r⟩ := one.map
  haveₛ⟨g,b,s⟩ := two.map
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l K₀ a b tn tn'
  refine ⟨rfl,Z.1.eq_of_same_members j i ?_⟩
  have sub {h g} (f : Fn0_d N U h) (r : ∀ x y, Rd_entry_d x y h → Rd_entry_d x y g) :
      M.MemberSubset h g := by
    intro p ph
    haveₛ⟨x,_,y,_,tag⟩ := f.1 p ph
    haveₛ⟨q,code,qg⟩ := r x y ⟨p,tag,ph⟩
    exact kpair_unique_l M Z.1 code tag ▸ qg
  intro p
  exact ⟨sub one.1 (fun x y h => (s x y).mpr ((r x y).mp h)) p,
    sub two.1 (fun x y h => (r x y).mpr ((s x y).mp h)) p⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
